//! Finite kernel sites or dynamic allocation in real SMT mode. References are indices into parallel field arrays.
//! The existing array verifier supplies bounds proofs, conditional updates and
//! snapshots. Dynamic allocations append to synchronized field arrays.
use super::{
    BTreeMap, BoolExpr, Expr, Kind, Node, NumExpr, P, StaticOperand, Stmt, Type, Types,
    class_fields, expr_type, lower_bool_expr, lower_expr,
};

#[derive(Default)]
pub(super) struct Heap {
    fields: BTreeMap<String, Field>,
    dynamic: bool,
    sites: usize,
}

// Each field maps object addresses to dense slots. Absent properties map to
// -1, so a read or a write must establish membership as well as non-nullness.
struct Field {
    ty: Type,
    values: String,
    slots: String,
    sites: Vec<usize>,
}

fn column(value: String) -> StaticOperand<String> {
    StaticOperand { value, awaits: 0 }
}

pub(super) fn body(node: P<Node>, types: &Types<'_>, enabled: bool) -> Result<Vec<Stmt>, String> {
    types.microtasks.borrow_mut().scan(node);
    if !enabled {
        return super::lower_block(node, types);
    }
    let dynamic = types.arithmetic == crate::ir::Arithmetic::Nonlinear;
    types.heap.replace(Some(Heap { dynamic, ..Heap::default() }));
    let mut body = super::lower_block(node, types)?;
    let heap = types.heap.take().ok_or("missing object heap")?;
    let mut prelude = Vec::new();
    for Field { ty, values: name, slots, sites } in heap.fields.into_values() {
        if dynamic {
            let (ty, value) = if ty == Type::Boolean {
                (Type::BooleanArray, Expr::BoolArray(Vec::new()))
            } else {
                (Type::NumberArray, Expr::Array(Vec::new()))
            };
            prelude.push(Stmt::Let { name, ty: Some(ty), value });
            continue;
        }
        let count = sites.len();
        let mut offsets = vec![Expr::Num(NumExpr::Const(-1)); heap.sites];
        for (index, address) in sites.into_iter().enumerate() {
            offsets[address] = Expr::Num(NumExpr::Const(index as i128));
        }
        prelude.push(Stmt::Let {
            name: slots,
            ty: Some(Type::NumberArray),
            value: Expr::Array(offsets),
        });
        let (ty, value) = if ty == Type::Boolean {
            (Type::BooleanArray, Expr::BoolArray(vec![Expr::Bool(BoolExpr::False); count]))
        } else {
            (Type::NumberArray, Expr::Array(vec![Expr::Num(NumExpr::Const(-1)); count]))
        };
        prelude.push(Stmt::Let { name, ty: Some(ty), value });
    }
    prelude.append(&mut body);
    Ok(prelude)
}

pub(super) fn binding(types: &Types<'_>, name: &str) -> Option<String> {
    let scope = types.record_scope_index(name)?;
    types.heap_refs.borrow().get(scope)?.get(name).cloned()
}

fn field(node: P<Node>, types: &Types<'_>) -> Result<Option<(Type, String, NumExpr)>, String> {
    if node.kind() != Kind::PropertyAccessExpression {
        return Ok(None);
    }
    let access = node.as_property_access_expression();
    let Some(address) = reference(access.expression(), types)? else {
        return Ok(None);
    };
    if access.question_dot_token().is_some() || access.name().kind() != Kind::Identifier {
        return Err("unsupported heap property access".to_owned());
    }
    let key = access.name().as_identifier().text();
    let state = types.heap.borrow();
    let heap = state.as_ref().ok_or("missing heap")?;
    let field = heap.fields.get(key).ok_or_else(|| format!("unknown heap field {key}"))?;
    if heap.dynamic {
        return Ok(Some((field.ty, field.values.clone(), address)));
    }
    let slot = NumExpr::DynamicIndex {
        name: column(field.slots.clone()),
        index: Box::new(address),
        span: types.span(node),
    };
    Ok(Some((field.ty, field.values.clone(), slot)))
}

pub(super) fn read(node: P<Node>, types: &Types<'_>) -> Result<Option<(Type, Expr)>, String> {
    let Some((ty, name, address)) = field(node, types)? else {
        return Ok(None);
    };
    let name = column(name);
    let index = Box::new(address);
    let span = types.span(node);
    let value = if ty == Type::Boolean {
        Expr::Bool(BoolExpr::DynamicIndex { name, index, span })
    } else {
        Expr::Num(NumExpr::DynamicIndex { name, index, span })
    };
    Ok(Some((ty, value)))
}

pub(super) fn reference(node: P<Node>, types: &Types<'_>) -> Result<Option<NumExpr>, String> {
    if types.heap.borrow().is_none() {
        return Ok(None);
    }
    match node.kind() {
        Kind::NullKeyword => Ok(Some(NumExpr::Const(-1))),
        Kind::Identifier
            if node.as_identifier().text() == "undefined" && super::builtin("undefined", types) =>
        {
            Ok(Some(NumExpr::Const(-2)))
        }
        Kind::Identifier => Ok(binding(types, node.as_identifier().text()).map(NumExpr::Var)),
        Kind::ParenthesizedExpression => {
            reference(node.as_parenthesized_expression().expression(), types)
        }
        Kind::NonNullExpression => reference(node.as_non_null_expression().expression(), types),
        Kind::AsExpression => reference(node.as_as_expression().expression(), types),
        Kind::PropertyAccessExpression => match read(node, types)? {
            Some((Type::Record, Expr::Num(n))) => Ok(Some(n)),
            _ => Ok(None),
        },
        Kind::ConditionalExpression => {
            let test = node.as_conditional_expression();
            match (reference(test.when_true(), types)?, reference(test.when_false(), types)?) {
                (Some(a), Some(b)) => Ok(Some(NumExpr::Ite {
                    cond: Box::new(lower_bool_expr(test.condition(), types)?),
                    then_value: Box::new(a),
                    else_value: Box::new(b),
                })),
                (None, None) => Ok(None),
                _ => Err("incompatible reference branches".to_owned()),
            }
        }
        _ => Ok(None),
    }
}

fn value(node: P<Node>, types: &Types<'_>, out: &mut Vec<Stmt>) -> Result<(Type, Expr), String> {
    if let Some(address) = allocate(node, types, out)? {
        return Ok((Type::Record, Expr::Num(address)));
    }
    let value = lower_expr(node, types)?;
    let ty = expr_type(&value, types).ok_or("unknown heap value type")?;
    Ok((ty, value))
}

pub(super) fn allocate(
    node: P<Node>,
    types: &Types<'_>,
    out: &mut Vec<Stmt>,
) -> Result<Option<NumExpr>, String> {
    if types.heap.borrow().is_none() {
        return Ok(None);
    }
    if !matches!(node.kind(), Kind::ObjectLiteralExpression | Kind::NewExpression) {
        // Keep separate path conditions for writes through a selected reference.
        let address = reference(node, types)?;
        if let Some(NumExpr::Ite { cond, then_value, else_value }) = address {
            let name = types.fresh("__heap_choice");
            out.push(Stmt::Let {
                name: name.clone(),
                ty: Some(Type::Number),
                value: Expr::Num(NumExpr::Const(-1)),
            });
            let assign = |value| vec![Stmt::Assign { name: name.clone(), value: Expr::Num(value) }];
            out.push(Stmt::If {
                cond: *cond,
                then_branch: assign(*then_value),
                else_branch: assign(*else_value),
            });
            return Ok(Some(NumExpr::Var(name)));
        }
        return Ok(address);
    }
    if types.arithmetic != crate::ir::Arithmetic::Nonlinear
        && types.targets.borrow().iter().any(|(_, kind)| *kind != Kind::SwitchStatement)
    {
        return Err(
            "heap allocation inside a loop requires an unbounded allocation model".to_owned()
        );
    }
    let mut entries = Vec::new();
    if node.kind() == Kind::NewExpression {
        for (name, item) in class_fields(node, types)? {
            let ty = expr_type(&item, types).ok_or("unknown class field type")?;
            entries.push((name, ty, item));
        }
    } else {
        for property in node.as_object_literal_expression().properties().nodes() {
            let (key, init) = match property.kind() {
                Kind::PropertyAssignment => {
                    let prop = property.as_property_assignment();
                    (prop.name(), prop.initializer())
                }
                Kind::ShorthandPropertyAssignment => {
                    let key = property.as_shorthand_property_assignment().name();
                    (key, key)
                }
                _ => return Err("only data properties are supported on the heap".to_owned()),
            };
            if key.kind() != Kind::Identifier || key.as_identifier().text() == "__proto__" {
                return Err("invalid heap field".to_owned());
            }
            let (ty, item) = value(init, types, out)?;
            // Freeze fields in source order before lowering nested allocations.
            let temp = types.fresh("__heap_value");
            let actual = if ty == Type::Record { Type::Number } else { ty };
            out.push(Stmt::Let { name: temp.clone(), ty: Some(actual), value: item });
            entries.push((key.as_identifier().text().to_owned(), ty, Expr::Var(temp)));
        }
    }
    let mut state = types.heap.borrow_mut();
    let heap = state.as_mut().ok_or("missing heap")?;
    if !heap.dynamic && (heap.sites >= 256 || entries.len() > 128) {
        return Err("heap allocation budget exceeded".to_owned());
    }
    let mut layout = BTreeMap::new();
    for (key, ty, _) in &entries {
        if !matches!(ty, Type::Number | Type::Boolean | Type::Record)
            || layout.insert(key.clone(), *ty).is_some()
        {
            return Err(
                "heap fields must be distinct numeric, boolean or reference fields".to_owned()
            );
        }
    }
    if heap.dynamic
        && (layout.is_empty() || (!heap.fields.is_empty() && !layout.keys().eq(heap.fields.keys())))
    {
        return Err("dynamic SMT nodes require a common nonempty field layout".to_owned());
    }
    for (key, ty) in layout {
        let field = heap.fields.entry(key.clone()).or_insert_with(|| Field {
            ty,
            values: types.fresh(&format!("__heap_{key}")),
            slots: types.fresh(&format!("__slots_{key}")),
            sites: Vec::new(),
        });
        if field.ty != ty {
            return Err(format!("heap field {key} must have one type across layouts"));
        }
        field.sites.push(heap.sites);
    }
    if heap.dynamic {
        let address = types.fresh("__address");
        let first = heap.fields.values().next().ok_or("missing column")?;
        out.push(Stmt::Let {
            name: address.clone(),
            ty: Some(Type::Number),
            value: Expr::Num(NumExpr::Length { name: column(first.values.clone()) }),
        });
        for (key, _, value) in entries {
            out.push(Stmt::ArrayPush {
                name: column(heap.fields[&key].values.clone()),
                value,
                destination: None,
            });
        }
        return Ok(Some(NumExpr::Var(address)));
    }
    if heap.fields.len() > 128 {
        return Err("heap field budget exceeded".to_owned());
    }
    let object = heap.sites;
    heap.sites += 1;
    for (key, _, value) in entries {
        let field = &heap.fields[&key];
        let name = field.values.clone();
        let address = field.sites.len() - 1;
        out.push(Stmt::AssignIndex {
            name: column(name),
            index: StaticOperand { value: address, awaits: 0 },
            value,
        });
    }
    Ok(Some(NumExpr::Const(object as i128)))
}

pub(super) fn declare(name: &str, address: NumExpr, types: &Types<'_>) -> Result<Stmt, String> {
    let temp = types.fresh(&format!("__ref_{name}"));
    types
        .heap_refs
        .borrow_mut()
        .last_mut()
        .ok_or("missing heap scope")?
        .insert(name.to_owned(), temp.clone());
    types.declare(name, Type::Record);
    Ok(Stmt::Let { name: temp, ty: Some(Type::Number), value: Expr::Num(address) })
}

pub(super) fn write(
    left: P<Node>,
    right: P<Node>,
    types: &Types<'_>,
) -> Result<Option<Vec<Stmt>>, String> {
    if types.heap.borrow().is_none() {
        return Ok(None);
    }
    let mut out = Vec::new();
    if left.kind() == Kind::Identifier
        && let Some(name) = binding(types, left.as_identifier().text())
    {
        let addr = allocate(right, types, &mut out)?.ok_or("expected a heap reference")?;
        out.push(Stmt::Assign { name, value: Expr::Num(addr) });
    } else if let Some((expected, name, address)) = field(left, types)? {
        let temp = types.fresh("__heap_target");
        out.push(Stmt::Let {
            name: temp.clone(),
            ty: Some(Type::Number),
            value: Expr::Num(address),
        });
        let (ty, value) = value(right, types, &mut out)?;
        if ty != expected {
            return Err("heap field type mismatch".to_owned());
        }
        out.push(Stmt::AssignDynamicIndex {
            name: column(name),
            index: Box::new(NumExpr::Var(temp)),
            value,
            span: types.span(left),
        });
    } else {
        return Ok(None);
    }
    Ok(Some(out))
}

// These facts are proved at entry and on every back edge like user invariants.
pub(super) fn invariants(types: &Types<'_>) -> Vec<BoolExpr> {
    use crate::ir::CmpOp;
    let state = types.heap.borrow();
    let Some(heap) = state.as_ref().filter(|h| h.dynamic) else { return Vec::new() };
    let mut lengths =
        heap.fields.values().map(|f| NumExpr::Length { name: column(f.values.clone()) });
    let Some(size) = lengths.next() else { return Vec::new() };
    let mut facts = vec![BoolExpr::compare(CmpOp::Ge, size.clone(), NumExpr::Const(0))];
    for length in lengths {
        facts.push(BoolExpr::compare(CmpOp::Eq, size.clone(), length));
    }
    for scope in types.heap_refs.borrow().iter() {
        for name in scope.values() {
            let addr = NumExpr::Var(name.clone());
            facts.push(BoolExpr::or(
                BoolExpr::or(
                    BoolExpr::compare(CmpOp::Eq, addr.clone(), NumExpr::Const(-1)),
                    BoolExpr::compare(CmpOp::Eq, addr.clone(), NumExpr::Const(-2)),
                ),
                BoolExpr::and(
                    BoolExpr::compare(CmpOp::Ge, addr.clone(), NumExpr::Const(0)),
                    BoolExpr::compare(CmpOp::Lt, addr, size.clone()),
                ),
            ));
        }
    }
    facts
}

pub(super) fn loop_formula(text: &str, types: &Types<'_>) -> Result<BoolExpr, String> {
    let state = types.heap.borrow();
    let Some(heap) = state.as_ref().filter(|h| h.dynamic) else {
        return crate::contracts::parse_condition(text, false, &types.predicates);
    };
    let mut nums = BTreeMap::from([("null".to_owned(), NumExpr::Const(-1))]);
    if super::builtin("undefined", types) {
        nums.insert("undefined".to_owned(), NumExpr::Const(-2));
    }
    for scope in types.heap_refs.borrow().iter() {
        for (name, temp) in scope {
            if binding(types, name).as_ref() != Some(temp) {
                continue;
            }
            nums.insert(name.clone(), NumExpr::Var(temp.clone()));
            for (key, field) in &heap.fields {
                if field.ty != Type::Boolean {
                    nums.insert(
                        format!("{name}.{key}"),
                        NumExpr::DynamicIndex {
                            name: column(field.values.clone()),
                            index: Box::new(NumExpr::Var(temp.clone())),
                            span: crate::ir::SourceSpan::default(),
                        },
                    );
                }
            }
        }
    }
    Ok(crate::contracts::parse_condition(text, true, &types.predicates)?
        .subst(&nums, &BTreeMap::new()))
}
