//! Candidate discovery only. The normal contract and induction checks must
//! discharge every generated clause, including recursive call edges.
use super::{Annotation, AnnotationKind as A, Kind, Node, P, Result, ident};

fn path(n: P<Node>) -> Option<String> {
    match n.kind() {
        Kind::Identifier => ident(n).ok(),
        Kind::PropertyAccessExpression => {
            let p = n.as_property_access_expression();
            Some(format!("{}.{}", path(p.expression())?, ident(p.name()).ok()?))
        }
        Kind::TrueKeyword => Some("true".into()),
        Kind::FalseKeyword => Some("false".into()),
        Kind::NullKeyword => Some("null".into()),
        _ => None,
    }
}

fn update(n: P<Node>) -> Option<String> {
    if n.kind() != Kind::ExpressionStatement {
        return None;
    }
    let expr = n.as_expression_statement().expression();
    if expr.kind() == Kind::BinaryExpression {
        let b = expr.as_binary_expression();
        if b.operator_token().kind() == Kind::EqualsToken
            && b.left().kind() == Kind::PropertyAccessExpression
        {
            return Some(format!("{} === {}", path(b.left())?, path(b.right())?));
        }
    }
    if expr.kind() == Kind::CallExpression {
        let c = expr.as_call_expression();
        if c.expression().kind() != Kind::PropertyAccessExpression {
            return None;
        }
        let m = c.expression().as_property_access_expression();
        let base = path(m.expression())?;
        return match (ident(m.name()).ok()?.as_str(), c.arguments().nodes()) {
            ("add", [k]) => Some(format!("{base}.has({})", path(*k)?)),
            ("set", [k, v]) => Some(format!(
                "{base}.has({}) && {base}.get({}) === {}",
                path(*k)?,
                path(*k)?,
                path(*v)?
            )),
            _ => None,
        };
    }
    None
}

pub(super) fn pop_target(n: P<Node>) -> Option<String> {
    if n.kind() == Kind::CallExpression {
        let callee = n.as_call_expression().expression();
        if callee.kind() == Kind::PropertyAccessExpression {
            let p = callee.as_property_access_expression();
            if ident(p.name()).ok()? == "pop" {
                return ident(p.expression()).ok();
            }
        }
    }
    let mut result = None;
    n.for_each_child(&mut |c| {
        result = pop_target(c);
        result.is_some()
    });
    result
}

pub(super) fn expand(node: P<Node>, anns: &mut Vec<Annotation>) -> Result<()> {
    let Some(seed) = anns.iter().find(|a| a.kind == A::Collections && a.text == "infer").cloned()
    else {
        return Ok(());
    };
    let body = node.as_function_declaration().body().ok_or("missing inference body")?;
    let stmts = body.as_block().statements().nodes();
    let mut posts = Vec::new();
    let mut recursive = false;
    for &stmt in stmts {
        if let Some(fact) = update(stmt) {
            posts.push(fact);
        }
        let ret = if stmt.kind() == Kind::IfStatement {
            stmt.as_if_statement().then_statement()
        } else {
            stmt
        };
        if ret.kind() == Kind::ReturnStatement
            && let Some(v) = ret.as_return_statement().expression()
        {
            if v.kind() == Kind::CallExpression {
                recursive = true;
            } else if let Some(name) = path(v) {
                posts.push(format!("result === {name}"));
            }
        }
    }
    if let Some(a) = pop_target(body) {
        posts.push(format!("{a}.length === 0"));
        if recursive && !anns.iter().any(|a| a.kind == A::Decreases) {
            anns.push(Annotation { kind: A::Decreases, text: format!("{a}.length"), ..seed });
        }
    }
    // Infer a write frame only for direct operations on entry parameters.
    // The usual frame checker still validates each access under aliases.
    if !anns.iter().any(|a| matches!(a.kind, A::Modifies | A::Pure))
        && stmts
            .iter()
            .all(|s| matches!(s.kind(), Kind::ExpressionStatement | Kind::ReturnStatement))
    {
        let params = node
            .parameters()
            .iter()
            .filter_map(|p| ident(p.as_parameter_declaration().name()).ok())
            .collect::<std::collections::BTreeSet<_>>();
        let mut writes = std::collections::BTreeSet::new();
        let direct = stmts.iter().all(|s| {
            if s.kind() == Kind::ReturnStatement {
                return s.as_return_statement().expression().and_then(path).is_some();
            }
            if update(*s).is_none() {
                return false;
            }
            let n = s.as_expression_statement().expression();
            let slot = if n.kind() == Kind::BinaryExpression {
                let prop = n.as_binary_expression().left().as_property_access_expression();
                let Ok(owner) = ident(prop.expression()) else {
                    return false;
                };
                if !params.contains(&owner) || path(n.as_binary_expression().right()).is_none() {
                    return false;
                }
                path(n.as_binary_expression().left())
            } else {
                ident(
                    n.as_call_expression()
                        .expression()
                        .as_property_access_expression()
                        .expression(),
                )
                .ok()
                .filter(|v| params.contains(v))
            };
            let Some(name) = slot else {
                return false;
            };
            writes.insert(name);
            true
        });
        if direct && !writes.is_empty() {
            anns.push(Annotation {
                kind: A::Modifies,
                text: writes.into_iter().collect::<Vec<_>>().join(", "),
                ..seed
            });
        }
    }
    if posts.is_empty() {
        return Err("no collection relation inferred".into());
    }
    for text in posts {
        anns.push(Annotation { kind: A::Ensures, text, ..seed.clone() });
    }
    Ok(())
}

pub(super) fn invariants(scope: P<Node>, loop_node: P<Node>) -> Vec<String> {
    let mut facts = Vec::new();
    if scope.kind() == Kind::Block {
        for &stmt in scope.as_block().statements().nodes() {
            if stmt == loop_node {
                break;
            }
            if let Some(fact) = update(stmt) {
                facts.push(fact);
            }
        }
    }
    if let Some(a) = pop_target(loop_node) {
        facts.push(format!("{a}.length <= old({a}.length)"));
    }
    facts
}
