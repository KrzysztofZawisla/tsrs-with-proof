//! Free value references in the synchronous collection subset. A handler
//! may never run during the comparison, so execution alone cannot tell us
//! which locations must be included in the observed closure.
use super::{Kind, Node, P, ident};
use std::collections::BTreeSet;

fn remove_binding(name: P<Node>, names: &mut BTreeSet<String>) -> Option<()> {
    if matches!(name.kind(), Kind::ArrayBindingPattern | Kind::ObjectBindingPattern) {
        for &element in name.as_binding_pattern().elements().nodes() {
            if element.kind() != Kind::BindingElement {
                return None;
            }
            let b = element.as_binding_element();
            if b.initializer().is_some()
                || b.property_name().is_some_and(|p| p.kind() == Kind::ComputedPropertyName)
            {
                return None;
            }
            remove_binding(b.name()?, names)?;
        }
    } else {
        names.remove(&ident(name).ok()?);
    }
    Some(())
}

fn remove_locals(list: P<Node>, names: &mut BTreeSet<String>) -> Option<()> {
    if list.kind() != Kind::VariableDeclarationList
        || !list.flags().intersects(tsrs_ast::NodeFlags::Let | tsrs_ast::NodeFlags::Const)
    {
        return None;
    }
    for d in list.as_variable_declaration_list().declarations().nodes() {
        remove_binding(d.as_variable_declaration().name(), names)?;
    }
    Some(())
}

pub(super) fn names(node: P<Node>) -> Option<BTreeSet<String>> {
    let mut free = BTreeSet::new();
    visit(node, &mut free)?;
    Some(free)
}

fn visit(n: P<Node>, free: &mut BTreeSet<String>) -> Option<()> {
    match n.kind() {
        Kind::Identifier => {
            free.insert(ident(n).ok()?);
        }
        Kind::ThisKeyword => {
            free.insert("this".into());
        }
        Kind::PropertyAccessExpression => {
            visit(n.as_property_access_expression().expression(), free)?;
        }
        Kind::PropertyAssignment => {
            if n.name()?.kind() == Kind::ComputedPropertyName {
                visit(n.name()?, free)?;
            }
            visit(n.as_property_assignment().initializer(), free)?;
        }
        Kind::VariableDeclaration => {
            if let Some(init) = n.as_variable_declaration().initializer() {
                visit(init, free)?;
            }
        }
        Kind::Block => {
            let mut local = BTreeSet::new();
            let statements = n.as_block().statements().nodes();
            for &stmt in statements {
                visit(stmt, &mut local)?;
            }
            for stmt in statements {
                if stmt.kind() == Kind::VariableStatement {
                    remove_locals(stmt.as_variable_statement().declaration_list(), &mut local)?;
                }
            }
            free.extend(local);
        }
        Kind::CatchClause => {
            let c = n.as_catch_clause();
            let mut local = names(c.block())?;
            if let Some(decl) = c.variable_declaration() {
                remove_binding(decl.as_variable_declaration().name(), &mut local)?;
            }
            free.extend(local);
        }
        Kind::ForOfStatement => {
            let loop_ = n.as_for_in_or_of_statement();
            visit(loop_.expression(), free)?;
            let mut local = names(loop_.statement())?;
            remove_locals(loop_.initializer(), &mut local)?;
            free.extend(local);
        }
        Kind::FunctionExpression
        | Kind::ArrowFunction
        | Kind::MethodDeclaration
        | Kind::GetAccessor
        | Kind::SetAccessor
        | Kind::FunctionDeclaration => {
            let mut local = names(n.body()?)?;
            if n.kind() != Kind::ArrowFunction {
                local.remove("this");
            }
            if matches!(n.kind(), Kind::FunctionExpression | Kind::FunctionDeclaration)
                && let Some(name) = n.name()
            {
                remove_binding(name, &mut local)?;
            }
            for p in n.parameters() {
                let param = p.as_parameter_declaration();
                if param.initializer().is_some() {
                    return None;
                }
                remove_binding(param.name(), &mut local)?;
            }
            free.extend(local);
        }
        _ if tsrs_ast::is_type_node(n) => {}
        _ if n.for_each_child(&mut |c| visit(c, free).is_none()) => return None,
        _ => {}
    }
    Some(())
}
