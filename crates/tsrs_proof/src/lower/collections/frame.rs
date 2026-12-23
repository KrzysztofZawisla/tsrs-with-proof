//! Frame locations are frozen at entry. Each enclosing caller's permissions
//! must hold independently, including for aliases passed to an inline helper.
use super::{
    Annotation, AnnotationKind, Builder, Kind, Node, P, Result, State, Term, Ty, field, formula,
    ident,
};
use std::collections::BTreeSet;

type Slots = Vec<(Term, Option<String>)>;
#[derive(Default)]
pub(super) struct Frame {
    reads: Vec<Slots>,
    writes: Vec<Slots>,
    preserves: Slots,
}
impl Frame {
    pub(super) fn active(&self) -> bool {
        !self.reads.is_empty() || !self.writes.is_empty() || !self.preserves.is_empty()
    }
    pub(super) fn restricts_reads(&self) -> bool {
        !self.reads.is_empty()
    }
}

// Do not allow effects which bypass the instrumented access paths.
fn unsupported(n: P<Node>, queue: Option<&str>) -> bool {
    if n.kind() == Kind::CallExpression {
        let c = n.as_call_expression();
        let target = c.expression();
        match target.kind() {
            Kind::Identifier
                if !matches!(ident(target).as_deref(), Ok("eval" | "Function" | "Symbol")) => {}
            Kind::PropertyAccessExpression => {
                let p = target.as_property_access_expression();
                // The queue lowering separately checks arity, source names,
                // closure shape and the absence of escaping queue references.
                if queue.is_some_and(|q| ident(p.expression()).as_deref() == Ok(q)) {
                    return c.arguments().nodes().iter().any(|&arg| {
                        if arg.kind() == Kind::ArrowFunction {
                            arg.body().is_none_or(|body| unsupported(body, queue))
                        } else {
                            unsupported(arg, queue)
                        }
                    });
                }
                if !matches!(
                    ident(p.name()).as_deref(),
                    Ok("has"
                        | "get"
                        | "set"
                        | "add"
                        | "delete"
                        | "clear"
                        | "includes"
                        | "push"
                        | "pop")
                ) || matches!(ident(p.expression()).as_deref(), Ok("Reflect" | "Object"))
                {
                    return true;
                }
            }
            _ => return true,
        }
    }
    matches!(
        n.kind(),
        Kind::NewExpression
            | Kind::ArrowFunction
            | Kind::FunctionExpression
            | Kind::ObjectLiteralExpression
            | Kind::ArrayLiteralExpression
            | Kind::ThrowStatement
            | Kind::ForOfStatement
            | Kind::WhileStatement
    ) || n.for_each_child(&mut |child| unsupported(child, queue))
}

impl Builder {
    fn location(&mut self, entry: &State, n: P<Node>) -> Result<(Term, Option<String>)> {
        match n.kind() {
            Kind::Identifier => {
                let v = self.expr(entry, n)?;
                if !matches!(v.0, Ty::Record | Ty::Array | Ty::Map | Ty::Set) {
                    return Err("expected record or collection in effect frame".into());
                }
                Ok((v, None))
            }
            Kind::PropertyAccessExpression => {
                let p = n.as_property_access_expression();
                if p.question_dot_token().is_some() {
                    return Err("optional frame location".into());
                }
                let v = self.receiver(entry, p.expression(), "field")?;
                if v.0 != Ty::Record {
                    return Err("use the whole collection for length or size effects".into());
                }
                Ok((v, Some(field(p.name())?)))
            }
            Kind::ElementAccessExpression => {
                let p = n.as_element_access_expression();
                if p.question_dot_token().is_some() {
                    return Err("optional frame location".into());
                }
                let v = self.expr(entry, p.expression())?;
                let key = match v.0 {
                    Ty::Record => self.property_key(entry, p.argument_expression())?.1,
                    Ty::Array => {
                        let arg = self.expr(entry, p.argument_expression())?;
                        let idx = self.index(entry, &arg)?;
                        self.check(entry, &format!("(and (<= 0 {idx}) (< {idx} 4294967295))"));
                        format!("(idx {idx})")
                    }
                    _ => return Err("expected array or ordinary record location".into()),
                };
                Ok((v, Some(key)))
            }
            _ => Err("expected object, field or indexed frame location".into()),
        }
    }
    pub(super) fn configure_frame(
        &mut self,
        entry: &State,
        body: P<Node>,
        anns: &[Annotation],
        parent: Option<&Frame>,
    ) -> Result<bool> {
        let mut pure = false;
        let mut reads = None;
        let mut writes = None;
        let mut frame = Frame::default();
        for a in anns {
            let slots = match a.kind {
                AnnotationKind::Pure => {
                    if !a.text.is_empty() {
                        return Err("@pure takes no arguments".into());
                    }
                    pure = true;
                    continue;
                }
                AnnotationKind::Reads => reads.get_or_insert_with(Vec::new),
                AnnotationKind::Modifies => writes.get_or_insert_with(Vec::new),
                AnnotationKind::Preserves => &mut frame.preserves,
                _ => continue,
            };
            for location in a.text.split(',') {
                slots.push(self.location(entry, formula(location.trim())?)?);
            }
        }
        if pure && writes.is_some() {
            return Err("@pure conflicts with @modifies".into());
        }
        if pure {
            writes = Some(Vec::new());
        }
        if let Some(outer) = parent {
            frame.reads.clone_from(&outer.reads);
            frame.writes.clone_from(&outer.writes);
        }
        frame.reads.extend(reads);
        frame.writes.extend(writes);
        let active = frame.active();
        let queue =
            anns.iter().find(|a| a.kind == AnnotationKind::Schedule).map(|a| a.text.as_str());
        if (active || parent.is_some_and(Frame::active))
            && (unsupported(body, queue)
                || entry.env.values().any(|v| {
                    !matches!(
                        v.0,
                        Ty::Record
                            | Ty::Js
                            | Ty::Array
                            | Ty::Map
                            | Ty::Set
                            | Ty::Literal
                            | Ty::Bool
                            | Ty::Count
                    )
                }))
        {
            return Err("unsupported indirect effect in frame".into());
        }
        self.frame = frame;
        Ok(active)
    }
    pub(super) fn access_frame(&mut self, st: &State, root: &Term, key: &str, write: bool) {
        if self.spec {
            return;
        }
        let lists = if write { &self.frame.writes } else { &self.frame.reads };
        for slots in lists {
            let mut allowed = "false".to_owned();
            for (r, k) in slots {
                let eq = match k {
                    None => "true".to_owned(),
                    Some(_) if key.is_empty() => continue,
                    Some(k) => format!("(= {k} {key})"),
                };
                allowed = format!("(or {allowed} (and (= {} {}) {eq}))", r.1, root.1);
            }
            self.failures.push(format!("(and {} (not {allowed}))", st.path));
        }
    }
    pub(super) fn preserve_frame(&mut self, st: &State) {
        for (root, key) in self.frame.preserves.clone() {
            let cells = |state: &State| match &key {
                Some(k) if root.0 == Ty::Array => state.slot(&root, &format!("(iv {k})")),
                Some(k) => format!("(select {} {k})", state.cells(&root)),
                None => state.cells(&root),
            };
            self.check(st, &format!("(= {} {})", cells(&self.entry), cells(st)));
            if key.is_none() && root.0 != Ty::Record {
                self.check(st, &format!("(= {} {})", self.entry.size(&root), st.size(&root)));
                if matches!(root.0, Ty::Map | Ty::Set) {
                    let addr = root.address();
                    self.check(
                        st,
                        &format!(
                            "(= (select {} {addr}) (select {} {addr}))",
                            self.entry.order, st.order
                        ),
                    );
                }
            }
        }
    }

    pub(super) fn watch_inputs(&mut self, body: P<Node>) {
        fn fields(n: P<Node>, names: &mut BTreeSet<String>) {
            if n.kind() == Kind::PropertyAccessExpression
                && (names.len() < 16 || crate::smt::full_heap())
                && let Ok(name) = ident(n.as_property_access_expression().name())
            {
                names.insert(name);
            }
            n.for_each_child(&mut |c| {
                fields(c, names);
                false
            });
        }
        let mut names = BTreeSet::new();
        fields(body, &mut names);
        let mut labels = Vec::new();
        for (name, v) in &self.entry.env {
            crate::smt::watch(&mut self.script, name, &v.1);
            if v.0 == Ty::Record {
                for key in &names {
                    labels.push((
                        format!("{name}.{key}"),
                        format!("(select {} {})", self.entry.cells(v), super::proxy::text_key(key)),
                    ));
                }
            } else if matches!(v.0, Ty::Map | Ty::Set | Ty::Array) {
                let size = if v.0 == Ty::Array { "length" } else { "size" };
                labels.push((format!("{name}.{size}"), self.entry.size(v)));
                if v.0 == Ty::Array {
                    for i in 0..4 {
                        labels.push((format!("{name}[{i}]"), self.entry.slot(v, &i.to_string())));
                    }
                }
            }
        }
        for (name, value) in
            labels.into_iter().take(if crate::smt::full_heap() { usize::MAX } else { 64 })
        {
            crate::smt::watch(&mut self.script, &name, &value);
        }
    }
}
