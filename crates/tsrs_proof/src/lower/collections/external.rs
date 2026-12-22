//! Open, ordinary prototype graphs. Instantiate one lookup equation at
//! each observed node. The unresolved suffix is a congruent SMT function
//! of the whole heap, object and key, never a depth-bounded default.
use super::{Annotation, AnnotationKind, Builder, Kind, Result, State, Term, Ty, formula, ident};

pub(super) fn external_inputs(st: &mut State, anns: &[Annotation]) -> Result<()> {
    for a in anns.iter().filter(|a| a.kind == AnnotationKind::Requires) {
        let n = formula(&a.text)?;
        if n.kind() != Kind::CallExpression {
            continue;
        }
        let c = n.as_call_expression();
        let ty = match ident(c.expression()).as_deref() {
            Ok("isPrototypeNode" | "isMutablePrototypeNode") => Ty::External,
            Ok("isExternalHandler" | "isExternalObject") => Ty::Opaque,
            Ok("isExternalAccessor") => Ty::ForeignAccessor,
            _ => continue,
        };
        let [arg] = c.arguments().nodes() else {
            return Err("expected one external input".into());
        };
        let r = st.env.get_mut(&ident(*arg)?).ok_or("missing external input")?;
        if r.0 != Ty::Js && r.0 != ty {
            return Err("incompatible external input type".into());
        }
        r.0 = ty;
    }
    Ok(())
}
#[derive(Clone, Default)]
pub(super) struct Effect {
    // None leaves the write footprint unrestricted. An empty list frames
    // every location, including lexical cells and descriptor layouts.
    writes: Option<Vec<(Term, String, Option<Term>)>>,
    completion: Option<Outcome>,
}
#[derive(Clone)]
enum Outcome {
    Normal,
    Return(Term),
    Throw(Term),
}

impl Builder {
    // In a postcondition the footprint is a proof obligation. Reconstruct
    // the allowed final heap from the entry snapshot, accounting for
    // aliases by address. No new assumptions are added to the path.
    pub(super) fn verify_frame(
        &mut self,
        st: &State,
        name: &str,
        args: &[super::P<super::Node>],
    ) -> Result<Term> {
        let width = match (name, args) {
            ("externalReadsOnly", []) => 2,
            ("externalWrites", [_, _, ..]) if args.len().is_multiple_of(2) => 2,
            ("externalStores", [_, _, _]) => 3,
            _ => return Err("expected a frame postcondition on ordinary records".into()),
        };
        let entry = self.entry.clone();
        let mut heap = entry.heap.clone();
        for pair in args.chunks(width) {
            let t = entry.binding(&ident(pair[0])?).ok_or("missing frame target")?;
            if t.0 != Ty::Record || pair[1].kind() != Kind::StringLiteral {
                return Err("expected an ordinary record and literal field".into());
            }
            let key = self.property_key(&entry, pair[1])?.1;
            let value = if width == 3 {
                self.expr(&entry, pair[2])?.js()?
            } else {
                format!("(select {} {key})", st.cells(t))
            };
            let addr = t.address();
            heap = self.define(
                "Heap",
                &format!("(store {heap} {addr} (store (select {heap} {addr}) {key} {value}))"),
            );
        }
        let mut equal = vec![
            format!("(= {heap} {})", st.heap),
            format!("(= {} {})", entry.links, st.links),
            format!("(= {} {})", entry.sizes, st.sizes),
            format!("(= {} {})", entry.order, st.order),
            format!("(= {} {})", entry.base_order, st.base_order),
            (entry.shapes == st.shapes).to_string(),
        ];
        for (id, v) in &entry.lexical {
            let after = st.lexical.get(id).ok_or("lost lexical cell")?;
            equal.push(format!("(= {} {})", v.js()?, after.js()?));
        }
        Ok(Term(Ty::Bool, format!("(and {})", equal.join(" "))))
    }
    // A concrete callback is checked on the actual receiver and arguments.
    // Preserve exceptions for the enclosing catch after checking @signals.
    pub(super) fn run_callback(
        &mut self,
        caller: &mut State,
        mut local: State,
        receiver: &Term,
        node: super::P<super::Node>,
        anns: &[Annotation],
    ) -> Result<Term> {
        let body = node.body().ok_or("missing callback body")?;
        let mark = self.errors.len();
        let post = std::mem::take(&mut self.post);
        let outer = if anns.is_empty() {
            None
        } else {
            let outer = std::mem::replace(&mut self.entry, local.clone());
            self.spec = true;
            for a in anns {
                match a.kind {
                    AnnotationKind::Requires => {
                        let ok = self.cond(&local, formula(&a.text)?)?;
                        self.check(&local, &ok);
                        local.path = self.define("Bool", &format!("(and {} {ok})", local.path));
                    }
                    AnnotationKind::Ensures => self.post.push(formula(&a.text)?),
                    AnnotationKind::Collections | AnnotationKind::Signals => {}
                    _ => return Err("expected synchronous callback contract".into()),
                }
            }
            if self.post.is_empty() {
                return Err("callback contract needs @ensures".into());
            }
            self.spec = false;
            Some(outer)
        };
        self.active_traps.push((receiver.1.clone(), node));
        self.exits.push(Vec::new());
        if body.kind() == Kind::Block {
            for exit in self.block(local, body)? {
                self.finish(exit, Term(Ty::Js, "undef".into()))?;
            }
        } else {
            let result = self.effect(&mut local, body)?;
            self.finish(local, result)?;
        }
        let exits = self.exits.pop().ok_or("missing callback frame")?;
        self.active_traps.pop();
        self.post = post;
        if let Some(outer) = outer {
            let errors = self.errors[mark..].to_vec();
            self.check_signals(mark, anns)?;
            self.errors.extend(errors);
            self.entry = outer;
        }
        self.unwind(mark, caller);
        self.join(caller, exits)
    }
    // Only standalone entry premises can authorize stronger summaries.
    // They describe the complete synchronous operation, including reentry.
    pub(super) fn effect_clause(&mut self, st: &State, n: super::P<super::Node>) -> Result<bool> {
        if n.kind() != Kind::CallExpression {
            return Ok(false);
        }
        let c = n.as_call_expression();
        let Ok(name) = ident(c.expression()) else { return Ok(false) };
        if !matches!(
            name.as_str(),
            "externalReadsOnly"
                | "externalWrites"
                | "externalStores"
                | "externalReturns"
                | "externalThrows"
                | "externalNoThrow"
        ) {
            return Ok(false);
        }
        let [source, operation, args @ ..] = c.arguments().nodes() else {
            return Err("expected external source and operation".into());
        };
        let source = st.env.get(&ident(*source)?).ok_or("missing external source")?;
        if !matches!(source.0, Ty::Opaque | Ty::ForeignAccessor) {
            return Err("declare the external input before specifying its effects".into());
        }
        let op =
            super::string_literal_value(*operation).ok_or("expected literal external operation")?;
        if !matches!(
            op.as_str(),
            "get"
                | "set"
                | "has"
                | "deleteProperty"
                | "getPrototypeOf"
                | "setPrototypeOf"
                | "isExtensible"
                | "preventExtensions"
                | "ownKeys"
                | "defineProperty"
                | "getOwnPropertyDescriptor"
                | "apply"
                | "construct"
        ) || (source.0 == Ty::ForeignAccessor && !matches!(op.as_str(), "get" | "set"))
        {
            return Err("unsupported external operation".into());
        }
        let key = (source.1.clone(), op.clone());
        let mut effect = self.effects.remove(&key).unwrap_or_default();
        match (name.as_str(), args) {
            ("externalReadsOnly", [])
            | ("externalWrites", [_, _, ..])
            | ("externalStores", [_, _, _]) => {
                if effect.writes.is_some() {
                    return Err("duplicate external write footprint".into());
                }
                let mut writes = Vec::new();
                let width = if name == "externalStores" { 3 } else { 2 };
                for pair in args.chunks(width) {
                    if pair.len() != width || pair[1].kind() != Kind::StringLiteral {
                        return Err("expected record and static field pairs".into());
                    }
                    let obj =
                        st.env.get(&ident(pair[0])?).ok_or("missing external write target")?;
                    if obj.0 != Ty::Record {
                        return Err("external writes require an ordinary record".into());
                    }
                    let field = self.property_key(st, pair[1])?.1;
                    let value = pair.get(2).map(|&v| self.expr(st, v)).transpose()?;
                    writes.push((obj.clone(), field, value));
                }
                effect.writes = Some(writes);
            }
            _ => {
                if effect.completion.is_some() {
                    return Err("duplicate external completion".into());
                }
                effect.completion = Some(match (name.as_str(), args) {
                    ("externalNoThrow", []) => Outcome::Normal,
                    ("externalReturns", [v]) if matches!(op.as_str(), "get" | "apply") => {
                        Outcome::Return(self.expr(st, *v)?)
                    }
                    ("externalThrows", [v]) => Outcome::Throw(self.expr(st, *v)?),
                    _ => return Err("invalid external effect clause".into()),
                });
            }
        }
        self.effects.insert(key, effect);
        Ok(true)
    }
    // Abstract the entire internal method, including handler lookup and
    // forwarding. Effects preceding an exception are observable in catch.
    pub(super) fn opaque_effect(
        &mut self,
        st: &mut State,
        source: Option<&Term>,
        op: &str,
    ) -> Result<Term> {
        if self.spec || st.binder_depth != 0 {
            return Err("external call in pure expression".into());
        }
        let effect = source
            .and_then(|s| self.effects.get(&(s.1.clone(), op.to_owned())))
            .cloned()
            .unwrap_or_default();
        if let Some(writes) = effect.writes {
            for (target, key, value) in writes {
                let cell = if let Some(value) = value {
                    value.js()?
                } else {
                    let v = self.arbitrary("V");
                    self.assume(&format!("(or (= {v} hole) (data {v}))"));
                    v
                };
                self.update(
                    st,
                    &target,
                    &format!("(store {} {key} {cell})", st.cells(&target)),
                    &st.size(&target),
                );
            }
        } else {
            self.forget_heap(st);
        }
        let throws = match effect.completion {
            Some(Outcome::Return(value)) => return Ok(value),
            Some(Outcome::Throw(value)) => {
                self.errors.push((st.clone(), value));
                st.path = "false".into();
                return Ok(Term(Ty::Bool, "false".into()));
            }
            Some(Outcome::Normal) => "false".into(),
            None => self.arbitrary("Bool"),
        };
        let v = self.arbitrary("V");
        let mut err = st.clone();
        err.path = self.define("Bool", &format!("(and {} {throws} (data {v}))", st.path));
        self.errors.push((err, Term(Ty::Js, v.clone())));
        let domain = match op {
            "getPrototypeOf" => format!("(or (= {v} nil) ((_ is obj) {v}))"),
            "construct" | "ownKeys" => format!("((_ is obj) {v})"),
            _ => format!("(data {v})"),
        };
        st.path = self.define("Bool", &format!("(and {} (not {throws}) {domain})", st.path));
        match op {
            "has" | "set" | "deleteProperty" | "setPrototypeOf" | "isExtensible"
            | "preventExtensions" | "defineProperty" => Ok(Term(Ty::Bool, self.arbitrary("Bool"))),
            _ => Ok(Term(Ty::Js, v)),
        }
    }
    pub(super) fn parent_of(&mut self, st: &State, r: &Term) -> Result<Term> {
        if st.binder_depth != 0 {
            return Err("bind prototype nodes outside quantifiers".into());
        }
        let x = r.js()?;
        self.check(st, &format!("(protoNode {x})"));
        let links = &st.links;
        let p = self.define("V", &format!("(parentOf {links} {x})"));
        self.assume(&format!("(=> (protoNode {x}) (and (>= (height {links} {x}) 0) (or (= {p} nil) (and (protoNode {p}) (>= (height {links} {p}) 0) (< (height {links} {p}) (height {links} {x}))))))"));
        Ok(Term(Ty::External, p))
    }
    pub(super) fn external_cell(
        &mut self,
        st: &State,
        r: &Term,
        key: &str,
        own: bool,
    ) -> Result<String> {
        self.parent_of(st, r)?;
        let links = &st.links;
        let heap = &st.heap;
        if own {
            return Ok(format!(
                "(ite (= {} (obj objectProto)) hole (select {} {key}))",
                r.1,
                st.cells(r)
            ));
        }
        let domain = self.define("Bool", &Self::data_key(key));
        // A visible ancestor may have just changed through another alias.
        // Instantiate its equation in this heap even if nobody read it.
        for node in std::iter::once(r).chain(
            st.env.values().filter(|v| matches!(v.0, Ty::External | Ty::Record) && v.1 != r.1),
        ) {
            let x = &node.1;
            let parent = format!("(parentOf {links} {x})");
            let slot =
                format!("(ite (= {x} (obj objectProto)) hole (select {} {key}))", st.cells(node));
            let tail = format!(
                "(ite (or (= {parent} nil) (= {parent} (obj objectProto))) hole (inherited {heap} {links} {parent} {key}))"
            );
            self.assume(&format!("(=> (and (protoNode {x}) {domain}) (= (inherited {heap} {links} {x} {key}) (ite (= {slot} hole) {tail} {slot})))"));
        }
        Ok(self.define("V", &format!("(inherited {heap} {links} {} {key})", r.1)))
    }
    // Reflexive reachability. Unknown suffixes remain symbolic. A
    // reverse edge is legal only when the proposed parent cannot reach
    // the receiver in the *old* graph.
    pub(super) fn reachable(&mut self, st: &State, start: &Term, needle: &Term) -> Result<String> {
        if st.binder_depth != 0 {
            return Err("bind prototype nodes outside quantifiers".into());
        }
        let l = &st.links;
        let x = start.js()?;
        let y = needle.js()?;
        self.check(st, &format!("(and (or (= {x} nil) (protoNode {x})) (protoNode {y}))"));
        for node in std::iter::once(start)
            .chain(st.env.values().filter(|v| matches!(v.0, Ty::External | Ty::Record)))
        {
            let n = node.js()?;
            let parent = format!("(parentOf {l} {n})");
            self.assume(&format!("(=> (and (protoNode {n}) (protoNode {y})) (= (reaches {l} {n} {y}) (or (= {n} {y}) (and (distinct {parent} nil) (reaches {l} {parent} {y})))))"));
            self.assume(&format!("(=> (and (protoNode {n}) (protoNode {y}) (distinct {n} {y}) (reaches {l} {n} {y})) (> (height {l} {n}) (height {l} {y})))"));
        }
        Ok(self.define("Bool", &format!("(and (distinct {x} nil) (reaches {l} {x} {y}))")))
    }
    fn rewire(&mut self, st: &mut State, r: &Term, parent: &Term) -> Result<Term> {
        let x = r.js()?;
        let p = parent.js()?;
        let old = self.parent_of(st, r)?.1;
        self.type_guard(st, &format!("(or (= {p} nil) ((_ is obj) {p}))"));
        let cycle = self.reachable(st, parent, r)?;
        self.check(
            st,
            &format!("(or (= {x} (obj objectProto)) (= (kind (addr {x})) 12) (= {p} {old}))"),
        );
        let ok = self.define(
            "Bool",
            &format!("(or (= {p} {old}) (and (= (kind (addr {x})) 12) (not {cycle})))"),
        );
        let l = &st.links;
        let changed =
            format!("(and {} {ok} (distinct {p} {old}) (or (= {p} nil) (protoNode {p})))", st.path);
        st.links = self.define("Links", &format!("(ite {changed} (store {l} (addr {x}) {p}) {l})"));
        Ok(Term(Ty::Bool, ok))
    }
    pub(super) fn external_op(
        &mut self,
        st: &mut State,
        r: &Term,
        op: &str,
        args: &[Term],
    ) -> Result<Term> {
        if op == "setPrototypeOf" {
            return self.rewire(st, r, &args[0]);
        }
        if op == "getPrototypeOf" {
            return self.parent_of(st, r);
        }
        let key = &args.first().ok_or("missing external key")?.1;
        match op {
            "get" => {
                Ok(Term(Ty::Js, format!("(readCell {})", self.external_cell(st, r, key, false)?)))
            }
            "has" => Ok(Term(
                Ty::Bool,
                format!("(distinct {} hole)", self.external_cell(st, r, key, false)?),
            )),
            "set" | "deleteProperty" => {
                let _ = self.parent_of(st, r)?;
                if op == "set"
                    && let Some(receiver) = args.get(2)
                {
                    return self.own_write(st, receiver, key, &args[1]);
                }
                self.check(st, &format!("(distinct {} (obj objectProto))", r.1));
                let v = if op == "set" { args[1].js()? } else { "hole".into() };
                self.update(st, r, &format!("(store {} {key} {v})", st.cells(r)), &st.size(r));
                Ok(Term(Ty::Bool, "true".into()))
            }
            _ => Err("unsupported external prototype operation".into()),
        }
    }
}
