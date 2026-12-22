//! Local protocol objects. A binding owns a handle, while its immutable
//! payload and mutable cursor are ordinary IR variables shared by aliases.
mod jobs;

use super::{
    BTreeMap, BoolExpr, CmpOp, Expr, Kind, ModifierFlags, Node, NumExpr, P, StaticOperand, Stmt,
    Type, Types, expr_type, generator_values, lower_expr, lower_num_expr, promise_argument,
    skip_awaits,
};

#[derive(Clone, Copy)]
pub(super) enum Settlement {
    Immediate,
    Reaction(usize),
    Unknown,
}

// Reactions attach in registration order. Settling a promise appends all
// waiting reactions to the tail, behind jobs already queued in this turn.
#[derive(Default)]
pub(super) struct Microtasks {
    jobs: Vec<Settlement>,
    first_suspend: Option<u32>,
}

impl Microtasks {
    pub(super) fn scan(&mut self, node: P<Node>) {
        if (node.kind() == Kind::AwaitExpression
            || (node.kind() == Kind::ForOfStatement
                && node.as_for_in_or_of_statement().await_modifier().is_some()))
            && let Some(end) = node.end().source_offset()
        {
            self.first_suspend = Some(self.first_suspend.map_or(end, |old| old.min(end)));
        }
        node.for_each_child(&mut |child| {
            self.scan(child);
            false
        });
    }

    fn enqueue(&mut self, parent: Settlement) -> Settlement {
        if matches!(parent, Settlement::Unknown) {
            return Settlement::Unknown;
        }
        let id = self.jobs.len();
        self.jobs.push(parent);
        Settlement::Reaction(id)
    }

    fn order(&self) -> Vec<usize> {
        let mut waiting = vec![Vec::new(); self.jobs.len()];
        let mut queue = std::collections::VecDeque::new();
        for (index, parent) in self.jobs.iter().enumerate() {
            match parent {
                Settlement::Immediate => queue.push_back(index),
                Settlement::Reaction(id) => waiting[*id].push(index),
                Settlement::Unknown => {}
            }
        }
        let mut order = vec![0; self.jobs.len()];
        let mut tick = 0;
        while let Some(id) = queue.pop_front() {
            order[id] = tick;
            tick += 1;
            queue.extend(waiting[id].iter().copied());
        }
        order
    }
}

#[derive(Clone)]
pub(super) enum Handle {
    Thenable { member: P<Node>, scope: usize },
    Custom { methods: BTreeMap<String, P<Node>>, asynchronous: bool, iterable: bool, scope: usize },
    Iterator { cursor: String, items: String, count: i128, asynchronous: bool, generator: bool },
    Step { done: BoolExpr, value: Option<NumExpr> },
    Promise { ready: Settlement, rejected: bool, value: Expr, ty: Type },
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

// Inline local iterator methods at the call site. Restrict captures to the
// declaration scope and reject nested calls to prevent recursive expansion.
fn custom(node: P<Node>, types: &Types<'_>) -> Result<Option<Handle>, String> {
    if node.kind() != Kind::ObjectLiteralExpression {
        return Ok(None);
    }
    let props = node.as_object_literal_expression().properties().nodes();
    if !props.iter().any(|p| {
        p.kind() == Kind::MethodDeclaration
            && p.name().is_some_and(|id| {
                id.kind() == Kind::Identifier && id.as_identifier().text() == "next"
            })
    }) {
        return Ok(None);
    }
    let mut methods = BTreeMap::new();
    let mut symbol = None;
    for &method in props {
        if method.kind() != Kind::MethodDeclaration
            || !method.parameters().is_empty()
            || method.as_method_declaration().asterisk_token().is_some()
        {
            return Err("iterator methods must be parameterless".to_owned());
        }
        let name = method.name().ok_or("missing iterator method name")?;
        let body = method.body().ok_or("missing iterator body")?;
        if name.kind() == Kind::ComputedPropertyName {
            let key = name.as_computed_property_name().expression;
            if key.kind() != Kind::PropertyAccessExpression || !super::builtin("Symbol", types) {
                return Err("expected iterator symbol".to_owned());
            }
            let key = key.as_property_access_expression();
            if key.expression().kind() != Kind::Identifier
                || key.expression().as_identifier().text() != "Symbol"
                || key.name().kind() != Kind::Identifier
                || symbol.is_some()
                || super::is_async_function(method)
                || !matches!(body.as_block().statements().nodes(), [ret] if ret.kind()==Kind::ReturnStatement && ret.as_return_statement().expression().is_some_and(|e|e.kind()==Kind::ThisKeyword))
            {
                return Err("iterator symbol must return this".to_owned());
            }
            symbol = Some(key.name().as_identifier().text());
        } else if name.kind() != Kind::Identifier
            || !matches!(name.as_identifier().text(), "next" | "return" | "throw")
            || methods.insert(name.as_identifier().text().to_owned(), method).is_some()
        {
            return Err("unexpected iterator member".to_owned());
        }
    }
    let asynchronous = super::is_async_function(methods["next"]);
    let expected = if asynchronous { "asyncIterator" } else { "iterator" };
    if symbol.is_some_and(|key| key != expected)
        || methods.values().any(|m| super::is_async_function(*m) != asynchronous)
    {
        return Err("iterator protocol mismatch".to_owned());
    }
    Ok(Some(Handle::Custom {
        methods,
        asynchronous,
        iterable: symbol.is_some(),
        scope: types.scopes.borrow().len(),
    }))
}

fn inline_step(method: P<Node>, types: &Types<'_>, out: &mut Vec<Stmt>) -> Result<Handle, String> {
    fn unsupported(n: P<Node>) -> bool {
        matches!(
            n.kind(),
            Kind::CallExpression | Kind::NewExpression | Kind::AwaitExpression | Kind::ThisKeyword
        ) || n.for_each_child(&mut unsupported)
    }
    let body = method.body().ok_or("missing iterator body")?;
    if unsupported(body) {
        return Err("unsupported call or receiver in iterator".to_owned());
    }
    let (last, prefix) =
        body.as_block().statements().nodes().split_last().ok_or("missing iterator result")?;
    for &stmt in prefix {
        if stmt.kind() != Kind::ExpressionStatement {
            return Err("expected iterator state update".to_owned());
        }
        out.extend(super::lower_stmt(stmt, types)?);
    }
    if last.kind() != Kind::ReturnStatement || !types.annotations(*last).is_empty() {
        return Err("expected iterator result return".to_owned());
    }
    let result = last.as_return_statement().expression().ok_or("missing iterator result")?;
    let (fields, _) = super::lower_object_literal_fields(result, types)?;
    let (mut done, mut value) = (None, None);
    for (key, expr) in fields {
        match key.as_str() {
            "done" => {
                done = Some(BoolExpr::Var(capture(
                    types,
                    out,
                    Type::Boolean,
                    Expr::Bool(super::expr_to_bool(expr)?),
                )));
            }
            "value" => {
                value = Some(NumExpr::Var(capture(
                    types,
                    out,
                    Type::Number,
                    Expr::Num(super::expr_to_num(expr)?),
                )));
            }
            _ => return Err("unexpected iterator result field".to_owned()),
        }
    }
    Ok(Handle::Step { done: done.ok_or("expected iterator done flag")?, value })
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
        if let Some(
            handle @ (Handle::Iterator { asynchronous, .. }
            | Handle::Custom { asynchronous, iterable: true, .. }),
        ) = lookup(types, access.expression())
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
    let handle = lookup(types, owner);
    if let Some(Handle::Custom { methods, scope, asynchronous, .. }) = &handle {
        if *scope != types.scopes.borrow().len() || !args.is_empty() || (*asynchronous && !awaited)
        {
            return Err(
                "custom iterator requires a direct step in its declaration scope".to_owned()
            );
        }
        let target = methods.get(&method).ok_or("unknown iterator method")?;
        return inline_step(*target, types, out).map(Some);
    }
    let Some(Handle::Iterator { cursor, items, count, asynchronous, generator }) = handle else {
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
    Ok(Some(Handle::Promise { ready: Settlement::Immediate, value, ty, rejected }))
}

// An unselected race participant must not hide an effectful initializer.
// Closed callbacks are checked by settled() before their result is used.
fn closed_chain(item: P<Node>, types: &Types<'_>) -> bool {
    if matches!(lookup(types, item), Some(Handle::Promise { .. })) {
        return true;
    }
    if let Some(arg) =
        promise_argument(item, "resolve", types).or_else(|| promise_argument(item, "reject", types))
    {
        return super::scalar_constant(arg)
            || (arg.kind() == Kind::Identifier
                && types.lookup(arg.as_identifier().text()).is_some());
    }
    member_call(item).is_some_and(|(owner, method, args)| {
        if matches!(method.as_str(), "race" | "any") {
            return owner.kind() == Kind::Identifier
                && owner.as_identifier().text() == "Promise"
                && super::builtin("Promise", types)
                && matches!(args.as_slice(),[a] if a.kind()==Kind::ArrayLiteralExpression);
        }
        matches!(method.as_str(), "then" | "catch" | "finally") && closed_chain(owner, types)
    })
}

fn ready_input(item: P<Node>, types: &Types<'_>) -> Result<Handle, String> {
    let handle = if super::scalar_constant(item) {
        let value = lower_expr(item, types)?;
        Handle::Promise {
            ready: Settlement::Immediate,
            ty: expr_type(&value, types).ok_or("unknown Promise type")?,
            value,
            rejected: false,
        }
    } else if closed_chain(item, types) {
        settled(item, types)?.ok_or("unsupported Promise chain")?
    } else {
        return Err("Promise combinator requires closed scalar outcomes".to_owned());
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
            // JS evaluates the entire array before attaching reactions.
            // Nested combinators can already have queued jobs at this point.
            let inputs = array
                .as_array_literal_expression()
                .elements()
                .nodes()
                .iter()
                .map(|&item| ready_input(item, types))
                .collect::<Result<Vec<_>, _>>()?;
            let mut candidates = Vec::new();
            for mut handle in inputs {
                let Handle::Promise { ready, rejected, .. } = &mut handle else {
                    return Err("expected Promise".to_owned());
                };
                let mut tasks = types.microtasks.borrow_mut();
                if matches!(ready, Settlement::Unknown)
                    || (!matches!(ready, Settlement::Immediate)
                        && (tasks.first_suspend.is_some_and(|end| end < types.span(node).end)
                            || !types.targets.borrow().is_empty()))
                {
                    return Err("unresolved Promise ordering across suspension or loop".to_owned());
                }
                *ready = tasks.enqueue(*ready);
                if (method == "race" || !*rejected)
                    && let Settlement::Reaction(job) = *ready
                {
                    candidates.push((job, handle));
                }
            }
            let order = types.microtasks.borrow().order();
            return candidates
                .into_iter()
                .min_by_key(|(job, _)| order[*job])
                .map(|(_, handle)| Some(handle))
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
            return Ok(Some(Handle::Promise { ready: Settlement::Unknown, value, ty, rejected }));
        }
        if matches!(method.as_str(), "then" | "catch")
            && let [callback] = args.as_slice()
            && callback.kind() == Kind::ArrowFunction
            && callback.modifiers().is_none()
            && let Some(Handle::Promise { value, ty, rejected, ready }) = settled(owner, types)?
        {
            let ready = types.microtasks.borrow_mut().enqueue(ready);
            if let Some(arg) = promise_argument(owner, "resolve", types)
                .or_else(|| promise_argument(owner, "reject", types))
                && arg.kind() != Kind::Identifier
                && !super::scalar_constant(arg)
            {
                return Err("capture the Promise before applying a callback".to_owned());
            }
            if (method == "catch") != rejected {
                return Ok(Some(Handle::Promise { ready, value, ty, rejected }));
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
                ready,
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
        && let Some(handle) = jobs::thenable(node, types)
    {
        bind(types, name, handle);
        return Ok(true);
    }
    if awaits == 0
        && let Some(handle) =
            lookup(types, node).or(iterator(node, types, out)?).or(custom(node, types)?)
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

// Recognize jobs whose entire observable state is in this block. A direct
// await of an immediate value enqueues a continuation behind current jobs.
// Jobs queued by a callback run after that continuation, on the next drain.
// A forwarding reaction still consumes a turn. An async terminal callback
// may suspend on immediate values. No observer can see its returned promise.
type Reactions = std::collections::VecDeque<Vec<P<Node>>>;

fn immediate_await(expr: P<Node>, types: &Types<'_>) -> bool {
    let (inner, awaits) = skip_awaits(expr);
    awaits == 1
        && (super::scalar_constant(inner)
            || promise_argument(inner, "resolve", types).is_some_and(super::scalar_constant))
}

fn reaction_body(arrow: P<Node>, types: &Types<'_>, terminal: bool) -> Option<Reactions> {
    if arrow.kind() != Kind::ArrowFunction || !arrow.parameters().is_empty() {
        return None;
    }
    let asynchronous = super::is_async_function(arrow);
    if asynchronous && !terminal || !asynchronous && arrow.modifiers().is_some() {
        return None;
    }
    let body = arrow.as_arrow_function().body()?;
    if body.kind() != Kind::Block {
        return None;
    }
    let mut jobs = Reactions::new();
    let mut steps = Vec::new();
    for &stmt in body.as_block().statements().nodes() {
        if asynchronous
            && stmt.kind() == Kind::ExpressionStatement
            && types.annotations(stmt).is_empty()
            && immediate_await(stmt.as_expression_statement().expression(), types)
        {
            jobs.push_back(std::mem::take(&mut steps));
        } else {
            steps.push(stmt);
        }
    }
    jobs.push_back(steps);
    Some(jobs)
}

fn update(expr: P<Node>, types: &Types<'_>) -> bool {
    fn boolean(n: P<Node>, types: &Types<'_>) -> bool {
        match n.kind() {
            Kind::TrueKeyword | Kind::FalseKeyword => true,
            Kind::Identifier => types.lookup(n.as_identifier().text()) == Some(Type::Boolean),
            Kind::PrefixUnaryExpression => {
                let unary = n.as_prefix_unary_expression();
                unary.operator() == Kind::ExclamationToken && boolean(unary.operand(), types)
            }
            _ => false,
        }
    }
    fn scalar(n: P<Node>, types: &Types<'_>) -> bool {
        match n.kind() {
            Kind::Identifier => types.lookup(n.as_identifier().text()) == Some(Type::Number),
            Kind::NumericLiteral => true,
            Kind::ParenthesizedExpression => {
                scalar(n.as_parenthesized_expression().expression(), types)
            }
            Kind::BinaryExpression => {
                let b = n.as_binary_expression();
                matches!(
                    b.operator_token().kind(),
                    Kind::PlusToken | Kind::MinusToken | Kind::AsteriskToken
                ) && scalar(b.left(), types)
                    && scalar(b.right(), types)
            }
            _ => false,
        }
    }
    if expr.kind() != Kind::BinaryExpression {
        return false;
    }
    let b = expr.as_binary_expression();
    if b.left().kind() == Kind::Identifier
        && b.operator_token().kind() == Kind::EqualsToken
        && boolean(b.left(), types)
        && boolean(b.right(), types)
    {
        return true;
    }
    b.left().kind() == Kind::Identifier
        && matches!(
            b.operator_token().kind(),
            Kind::EqualsToken | Kind::PlusEqualsToken | Kind::MinusEqualsToken
        )
        && scalar(b.left(), types)
        && scalar(b.right(), types)
}

pub(super) fn schedule(
    nodes: &[P<Node>],
    types: &Types<'_>,
    out: &mut Vec<Stmt>,
) -> Result<usize, String> {
    let mut jobs = jobs::Queue::default();
    for (index, &stmt) in nodes.iter().enumerate() {
        if stmt.kind() != Kind::ExpressionStatement || !types.annotations(stmt).is_empty() {
            break;
        }
        let expr = stmt.as_expression_statement().expression();
        if jobs.register(expr, types, out)? {
            continue;
        }
        if jobs.wait_for(expr, types, out)? {
            if jobs.is_empty() {
                return Ok(index + 1);
            }
            continue;
        }
        if jobs.is_empty() {
            return Ok(0);
        }
        if update(expr, types) {
            out.extend(super::lower_expression_node(expr, types)?);
            continue;
        }
        if !immediate_await(expr, types) {
            break;
        }
        out.extend(super::lower_stmt(stmt, types)?);
        jobs.checkpoint(types, out)?;
        if jobs.is_empty() {
            return Ok(index + 1);
        }
    }
    if jobs.is_empty() {
        Ok(0)
    } else {
        Err("pending microtasks require a direct await of an immediate value".to_owned())
    }
}
