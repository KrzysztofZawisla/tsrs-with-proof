//! Local protocol objects. A binding owns a handle, while its immutable
//! payload and mutable cursor are ordinary IR variables shared by aliases.
use super::{
    BTreeMap, BoolExpr, CmpOp, Expr, Kind, ModifierFlags, Node, NumExpr, P, StaticOperand, Stmt,
    Type, Types, expr_type, generator_values, lower_expr, lower_num_expr, promise_argument,
    skip_awaits,
};

#[derive(Clone)]
pub(super) enum Handle {
    Iterator { cursor: String, items: String, count: i128, asynchronous: bool, generator: bool },
    Step { done: BoolExpr, value: Option<NumExpr> },
    Promise { ready: bool, rejected: bool, value: Expr, ty: Type },
}

fn lookup(types: &Types<'_>, node: P<Node>) -> Option<Handle> {
    if node.kind() != Kind::Identifier {
        return None;
    }
    let name = node.as_identifier().text();
    let index = types.record_scope_index(name)?;
    types.handles.borrow().get(index)?.get(name).cloned()
}

fn bind(types: &Types<'_>, name: &str, handle: Handle) {
    types.declare(name, Type::Record);
    if let Some(scope) = types.handles.borrow_mut().last_mut() {
        scope.insert(name.to_owned(), handle);
    }
}

fn capture(types: &Types<'_>, out: &mut Vec<Stmt>, ty: Type, value: Expr) -> String {
    let name = types.fresh("__protocol");
    types.declare(&name, ty);
    out.push(Stmt::Let { name: name.clone(), ty: Some(ty), value });
    name
}

fn member_call(node: P<Node>) -> Option<(P<Node>, String, Vec<P<Node>>)> {
    if node.kind() != Kind::CallExpression {
        return None;
    }
    let call = node.as_call_expression();
    if call.expression().kind() != Kind::PropertyAccessExpression
        || call.question_dot_token().is_some()
    {
        return None;
    }
    let access = call.expression().as_property_access_expression();
    if access.name().kind() != Kind::Identifier || access.question_dot_token().is_some() {
        return None;
    }
    Some((
        access.expression(),
        access.name().as_identifier().text().to_owned(),
        call.arguments().nodes().to_vec(),
    ))
}

fn iterator(
    node: P<Node>,
    types: &Types<'_>,
    out: &mut Vec<Stmt>,
) -> Result<Option<Handle>, String> {
    if node.kind() != Kind::CallExpression {
        return Ok(None);
    }
    let call = node.as_call_expression();
    if !call.arguments().nodes().is_empty() {
        return Ok(None);
    }
    let name = call.expression();
    let (nodes, terminal, asynchronous) = if name.kind() == Kind::Identifier
        && !types.is_bound(name.as_identifier().text())
    {
        let Some(generator) = types.file.statements.nodes().iter().copied().find(|stmt| {
            stmt.kind() == Kind::FunctionDeclaration
                && stmt.as_function_declaration().asterisk_token().is_some()
                && stmt
                    .as_function_declaration()
                    .name()
                    .is_some_and(|id| id.as_identifier().text() == name.as_identifier().text())
        }) else {
            return Ok(None);
        };
        let values = generator_values(generator, types.file)?;
        let body = generator.as_function_declaration().body().ok_or("missing generator body")?;
        let terminal = body.as_block().statements().nodes().last().and_then(|stmt| {
            if stmt.kind() == Kind::ReturnStatement {
                stmt.as_return_statement().expression()
            } else {
                None
            }
        });
        (values, terminal, generator.modifier_flags().contains(ModifierFlags::Async))
    } else if name.kind() == Kind::ElementAccessExpression {
        let access = name.as_element_access_expression();
        let symbol = access.argument_expression();
        if symbol.kind() != Kind::PropertyAccessExpression {
            return Ok(None);
        }
        let key = symbol.as_property_access_expression();
        if key.expression().kind() != Kind::Identifier
            || key.expression().as_identifier().text() != "Symbol"
            || !super::builtin("Symbol", types)
            || key.name().kind() != Kind::Identifier
        {
            return Ok(None);
        }
        let method = key.name().as_identifier().text();
        if let Some(handle @ Handle::Iterator { asynchronous, .. }) =
            lookup(types, access.expression())
        {
            let expected = if asynchronous { "asyncIterator" } else { "iterator" };
            if method != expected {
                return Err("iterator protocol mismatch".to_owned());
            }
            return Ok(Some(handle));
        }
        if method != "iterator" || access.expression().kind() != Kind::ArrayLiteralExpression {
            return Ok(None);
        }
        (access.expression().as_array_literal_expression().elements().nodes().to_vec(), None, false)
    } else {
        return Ok(None);
    };
    let count = nodes.len() as i128;
    let values = nodes
        .into_iter()
        .chain(terminal)
        .map(|item| lower_num_expr(item, types).map(Expr::Num))
        .collect::<Result<Vec<_>, _>>()?;
    let items = capture(types, out, Type::NumberArray, Expr::Array(values));
    let cursor = capture(types, out, Type::Number, Expr::Num(NumExpr::Const(0)));
    Ok(Some(Handle::Iterator {
        cursor,
        items,
        count,
        asynchronous,
        generator: name.kind() == Kind::Identifier,
    }))
}

fn advance(
    node: P<Node>,
    awaited: bool,
    types: &Types<'_>,
    out: &mut Vec<Stmt>,
) -> Result<Option<Handle>, String> {
    let Some((owner, method, args)) = member_call(node) else {
        return Ok(None);
    };
    let Some(Handle::Iterator { cursor, items, count, asynchronous, generator }) =
        lookup(types, owner)
    else {
        return Ok(None);
    };
    if asynchronous && !awaited {
        return Err("async iterator operations must be awaited".to_owned());
    }
    let close = Stmt::Assign { name: cursor.clone(), value: Expr::Num(NumExpr::Const(count + 1)) };
    let step = match (method.as_str(), args.as_slice()) {
        ("next", [] | [_]) => {
            // Standalone literal yields discard resume inputs. Evaluate them once.
            if let [arg] = args.as_slice() {
                capture(types, out, Type::Number, Expr::Num(lower_num_expr(*arg, types)?));
            }
            let position =
                capture(types, out, Type::Number, Expr::Num(NumExpr::Var(cursor.clone())));
            let index = NumExpr::Var(position);
            let done = BoolExpr::compare(CmpOp::Ge, index.clone(), NumExpr::Const(count));
            out.push(Stmt::Assign {
                name: cursor,
                value: Expr::Num(NumExpr::add(index.clone(), NumExpr::Const(1))),
            });
            // Reading an exhausted iterator's undefined value fails bounds checking.
            let value = NumExpr::DynamicIndex {
                name: StaticOperand { value: items, awaits: 0 },
                index: Box::new(index),
                span: types.span(node),
            };
            Handle::Step { done, value: Some(value) }
        }
        ("return", []) if generator => {
            out.push(close);
            Handle::Step { done: BoolExpr::True, value: None }
        }
        ("return", [arg]) if generator => {
            let value = capture(types, out, Type::Number, Expr::Num(lower_num_expr(*arg, types)?));
            out.push(close);
            Handle::Step { done: BoolExpr::True, value: Some(NumExpr::Var(value)) }
        }
        ("throw", [arg]) if generator => {
            let value = capture(types, out, Type::Number, Expr::Num(lower_num_expr(*arg, types)?));
            out.push(close);
            out.push(Stmt::Throw(Expr::Var(value)));
            Handle::Step { done: BoolExpr::True, value: None }
        }
        _ => return Err("unsupported iterator operation".to_owned()),
    };
    Ok(Some(step))
}

pub(super) fn property(node: P<Node>, types: &Types<'_>) -> Option<Expr> {
    if node.kind() != Kind::PropertyAccessExpression {
        return None;
    }
    let access = node.as_property_access_expression();
    if access.name().kind() != Kind::Identifier {
        return None;
    }
    let Handle::Step { done, value } = lookup(types, access.expression())? else {
        return None;
    };
    match access.name().as_identifier().text() {
        "done" => Some(Expr::Bool(done)),
        "value" => value.map(Expr::Num),
        _ => None,
    }
}

// An expression-bodied executor settles synchronously exactly once.
fn executor(node: P<Node>, types: &Types<'_>) -> Result<Option<(P<Node>, bool)>, String> {
    if node.kind() != Kind::NewExpression {
        return Ok(None);
    }
    let ctor = node.as_new_expression();
    let callee = ctor.expression();
    if callee.kind() != Kind::Identifier
        || callee.as_identifier().text() != "Promise"
        || !super::builtin("Promise", types)
    {
        return Ok(None);
    }
    let args = ctor.arguments().ok_or("missing Promise executor")?;
    let [arrow] = args.nodes() else {
        return Err("expected one Promise executor".to_owned());
    };
    if arrow.kind() != Kind::ArrowFunction
        || arrow.modifiers().is_some()
        || !(1..=2).contains(&arrow.parameters().len())
    {
        return Err("expected a synchronous Promise executor".to_owned());
    }
    let mut names = Vec::new();
    for p in arrow.parameters() {
        let param = p.as_parameter_declaration();
        if param.name().kind() != Kind::Identifier
            || param.initializer().is_some()
            || param.dot_dot_dot_token().is_some()
        {
            return Err("unsupported Promise executor parameter".to_owned());
        }
        names.push(param.name().as_identifier().text());
    }
    let body = arrow.as_arrow_function().body().ok_or("missing executor body")?;
    if body.kind() == Kind::CallExpression {
        let call = body.as_call_expression();
        if call.expression().kind() == Kind::Identifier
            && let Some(index) =
                names.iter().position(|name| *name == call.expression().as_identifier().text())
            && let [value] = call.arguments().nodes()
            && (super::scalar_constant(*value)
                || (value.kind() == Kind::Identifier
                    && !names.contains(&value.as_identifier().text())))
        {
            return Ok(Some((*value, index == 1)));
        }
    }
    Err("expected a single scalar resolve or reject call".to_owned())
}

fn immediate(node: P<Node>, types: &Types<'_>) -> Result<Option<Handle>, String> {
    if let Some(handle @ Handle::Promise { .. }) = lookup(types, node) {
        return Ok(Some(handle));
    }
    let (item, rejected) = if let Some(item) = promise_argument(node, "resolve", types) {
        if let Some(handle @ Handle::Promise { .. }) = lookup(types, item) {
            return Ok(Some(handle));
        }
        (item, false)
    } else if let Some(item) = promise_argument(node, "reject", types) {
        (item, true)
    } else if let Some(result) = executor(node, types)? {
        result
    } else {
        return Ok(None);
    };
    let value = lower_expr(item, types)?;
    let ty = expr_type(&value, types).ok_or("unknown Promise payload")?;
    if !matches!(ty, Type::Number | Type::Boolean | Type::String) {
        return Err("Promise payload must be scalar".to_owned());
    }
    Ok(Some(Handle::Promise { ready: true, value, ty, rejected }))
}

fn ready_input(item: P<Node>, types: &Types<'_>) -> Result<Handle, String> {
    let handle = if super::scalar_constant(item) {
        let value = lower_expr(item, types)?;
        Handle::Promise {
            ready: true,
            ty: expr_type(&value, types).ok_or("unknown Promise type")?,
            value,
            rejected: false,
        }
    } else if let Some(handle @ Handle::Promise { ready: true, .. }) = lookup(types, item) {
        handle
    } else if let Some(arg) =
        promise_argument(item, "resolve", types).or_else(|| promise_argument(item, "reject", types))
        && super::scalar_constant(arg)
    {
        immediate(item, types)?.ok_or("invalid Promise")?
    } else {
        return Err("Promise combinator requires already settled values".to_owned());
    };
    Ok(handle)
}

pub(super) fn all_value(item: P<Node>, types: &Types<'_>) -> Result<Expr, String> {
    match ready_input(item, types)? {
        Handle::Promise { value, rejected: false, .. } => Ok(Expr::Await(Box::new(value))),
        _ => Err("Promise.all requires fulfilled values".to_owned()),
    }
}

pub(super) fn all_settled(
    array: P<Node>,
    names: &[String],
    types: &Types<'_>,
) -> Result<Vec<Stmt>, String> {
    if array.kind() != Kind::ArrayLiteralExpression {
        return Err("Promise.allSettled requires an array literal".to_owned());
    }
    let elements = array.as_array_literal_expression().elements().nodes();
    if names.len() > elements.len() {
        return Err("too many Promise.allSettled bindings".to_owned());
    }
    let outcomes =
        elements.iter().map(|item| ready_input(*item, types)).collect::<Result<Vec<_>, _>>()?;
    let mut out = Vec::new();
    for (name, outcome) in names.iter().zip(outcomes) {
        let Handle::Promise { value, rejected, ty, .. } = outcome else {
            return Err("expected Promise outcome".to_owned());
        };
        let (status, key) = if rejected { ("rejected", "reason") } else { ("fulfilled", "value") };
        let state = capture(types, &mut out, Type::String, Expr::String(status.to_owned()));
        let payload = capture(types, &mut out, ty, Expr::Await(Box::new(value)));
        types.declare_record(
            name,
            BTreeMap::from([("status".to_owned(), Type::String), (key.to_owned(), ty)]),
            BTreeMap::from([
                ("status".to_owned(), (state, Type::String)),
                (key.to_owned(), (payload, ty)),
            ]),
            vec!["status".to_owned(), key.to_owned()],
        );
    }
    Ok(out)
}

fn settled(node: P<Node>, types: &Types<'_>) -> Result<Option<Handle>, String> {
    if let Some(promise) = immediate(node, types)? {
        return Ok(Some(promise));
    }
    if let Some((owner, method, args)) = member_call(node) {
        if owner.kind() == Kind::Identifier
            && owner.as_identifier().text() == "Promise"
            && super::builtin("Promise", types)
            && matches!(method.as_str(), "race" | "any")
            && let [array] = args.as_slice()
            && array.kind() == Kind::ArrayLiteralExpression
        {
            let mut selected = None;
            for item in array.as_array_literal_expression().elements().nodes() {
                let handle = ready_input(*item, types)?;
                if selected.is_none()
                    && (method == "race"
                        || matches!(handle, Handle::Promise { rejected: false, .. }))
                {
                    selected = Some(handle);
                }
            }
            return selected
                .map(|mut handle| {
                    if let Handle::Promise { ready, .. } = &mut handle {
                        *ready = false;
                    }
                    Some(handle)
                })
                .ok_or_else(|| "pending race or aggregate rejection is unsupported".to_owned());
        }
        if method == "finally"
            && let [callback] = args.as_slice()
            && callback.kind() == Kind::ArrowFunction
            && callback.parameters().is_empty()
            && callback.modifiers().is_none()
            && let Some(body) = callback.as_arrow_function().body()
            && (super::scalar_constant(body)
                || (body.kind() == Kind::Block && body.as_block().statements().nodes().is_empty()))
            && let Some(Handle::Promise { value, ty, rejected, .. }) = settled(owner, types)?
        {
            return Ok(Some(Handle::Promise { ready: false, value, ty, rejected }));
        }
        if matches!(method.as_str(), "then" | "catch")
            && let [callback] = args.as_slice()
            && callback.kind() == Kind::ArrowFunction
            && callback.modifiers().is_none()
            && let Some(Handle::Promise { value, ty, rejected, .. }) = settled(owner, types)?
        {
            if let Some(arg) = promise_argument(owner, "resolve", types)
                .or_else(|| promise_argument(owner, "reject", types))
                && arg.kind() != Kind::Identifier
                && !super::scalar_constant(arg)
            {
                return Err("capture the Promise before applying a callback".to_owned());
            }
            if (method == "catch") != rejected {
                return Ok(Some(Handle::Promise { ready: false, value, ty, rejected }));
            }
            let [param] = callback.parameters() else {
                return Err("expected one Promise callback parameter".to_owned());
            };
            let id = param.as_parameter_declaration();
            if ty != Type::Number
                || id.name().kind() != Kind::Identifier
                || id.initializer().is_some()
                || id.dot_dot_dot_token().is_some()
            {
                return Err("only numeric Promise callback bindings are supported".to_owned());
            }
            let name = id.name().as_identifier().text();
            let body = callback.as_arrow_function().body().ok_or("missing callback body")?;
            if !pure_callback(body, name) {
                return Err("Promise callbacks must be closed arithmetic expressions".to_owned());
            }
            let arg = super::expr_to_num(value)?;
            let result =
                lower_num_expr(body, types)?.subst(&BTreeMap::from([(name.to_owned(), arg)]));
            return Ok(Some(Handle::Promise {
                ready: false,
                value: Expr::Num(result),
                ty: Type::Number,
                rejected: false,
            }));
        }
    }
    Ok(None)
}

fn pure_callback(node: P<Node>, name: &str) -> bool {
    match node.kind() {
        Kind::Identifier => node.as_identifier().text() == name,
        Kind::NumericLiteral => true,
        Kind::ParenthesizedExpression => {
            pure_callback(node.as_parenthesized_expression().expression(), name)
        }
        Kind::BinaryExpression => {
            let b = node.as_binary_expression();
            matches!(
                b.operator_token().kind(),
                Kind::PlusToken | Kind::MinusToken | Kind::AsteriskToken
            ) && pure_callback(b.left(), name)
                && pure_callback(b.right(), name)
        }
        _ => false,
    }
}

pub(super) fn declaration(
    name: &str,
    init: P<Node>,
    types: &Types<'_>,
    out: &mut Vec<Stmt>,
) -> Result<bool, String> {
    let (node, awaits) = skip_awaits(init);
    if let Some(handle) = advance(node, awaits > 0, types, out)? {
        bind(types, name, handle);
        return Ok(true);
    }
    if awaits == 0
        && let Some(handle) = lookup(types, node).or(iterator(node, types, out)?)
    {
        bind(types, name, handle);
        return Ok(true);
    }
    let Some(Handle::Promise { value, ty, rejected, ready }) = settled(node, types)? else {
        return Ok(false);
    };
    if awaits > 0 {
        types.declare(name, ty);
        if rejected {
            out.push(Stmt::Throw(value));
        } else {
            out.push(Stmt::Let {
                name: name.to_owned(),
                ty: Some(ty),
                value: Expr::Await(Box::new(value)),
            });
        }
    } else {
        let snapshot = capture(types, out, ty, value);
        bind(types, name, Handle::Promise { ready, value: Expr::Var(snapshot), ty, rejected });
    }
    Ok(true)
}

pub(super) fn awaited(node: P<Node>, types: &Types<'_>) -> Result<Option<(bool, Expr)>, String> {
    let (inner, awaits) = skip_awaits(node);
    if awaits == 0 {
        return Ok(None);
    }
    let Some(Handle::Promise { value, rejected, .. }) = settled(inner, types)? else {
        return Ok(None);
    };
    Ok(Some((rejected, Expr::Await(Box::new(value)))))
}

pub(super) fn statement(node: P<Node>, types: &Types<'_>) -> Result<Option<Vec<Stmt>>, String> {
    let (inner, awaits) = skip_awaits(node);
    let mut out = Vec::new();
    if advance(inner, awaits > 0, types, &mut out)?.is_some() {
        return Ok(Some(out));
    }
    if let Some((rejected, value)) = awaited(node, types)? {
        return Ok(Some(vec![if rejected { Stmt::Throw(value) } else { Stmt::Expr(value) }]));
    }
    Ok(None)
}
