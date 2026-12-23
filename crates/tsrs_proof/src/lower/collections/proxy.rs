//! Symbolic Proxy operations. Each supported internal method executes its
//! handler in a separate lexical frame over the caller's live stores.
use super::{AnnotationKind, annotations_for_node, assigned, formula};
use super::{Builder, Kind, Node, P, Result, State, Term, Ty, check_binding, field, ident};
use crate::smt::proxy_product::{Capture, Layout, Node as Observation};
use std::collections::BTreeMap;
use std::fmt::Write as _;
mod captures;

pub(super) const TRAPS: [&str; 13] = [
    "get",
    "set",
    "has",
    "deleteProperty",
    "getPrototypeOf",
    "setPrototypeOf",
    "isExtensible",
    "preventExtensions",
    "ownKeys",
    "defineProperty",
    "getOwnPropertyDescriptor",
    "apply",
    "construct",
];

#[derive(Clone)]
pub(super) struct Proxy {
    file: P<super::SourceFile>,
    pub(super) target: Term,
    pub(super) handler: Option<Term>,
    pub(super) captures: BTreeMap<String, Term>,
    traps: BTreeMap<String, P<Node>>,
    callable: Option<P<Node>>,
}

pub(super) fn text_key(s: &str) -> String {
    let mut encoded = String::new();
    for u in s.encode_utf16() {
        let _ = write!(encoded, "{u:04x}");
    }
    format!("(txt \"{encoded}\")")
}

impl Proxy {
    pub(super) fn ordinary_receiver(&self) -> bool {
        !self.traps.contains_key("defineProperty")
            && !self.traps.contains_key("getOwnPropertyDescriptor")
    }
}
fn missing() -> Term {
    Term(Ty::Js, "undef".into())
}

fn observe_code(
    obs: &mut Observation,
    st: &State,
    file: P<super::SourceFile>,
    node: P<Node>,
    op: &str,
    captures: &BTreeMap<String, Term>,
) -> Option<()> {
    let span = super::super::source_span(file, node);
    let source = file.text().get(span.start as usize..span.end as usize)?;
    if source.is_empty() {
        return None;
    }
    obs.code.insert(op.to_owned(), super::super::source_hash(source));
    for name in captures::names(node)? {
        let Some(t) = captures.get(&name) else {
            // Only intrinsics with fixed meaning in this fragment can be
            // absent from a closed environment. In particular direct eval,
            // later unresolved bindings and untracked helpers are opaque.
            if matches!(
                name.as_str(),
                "undefined"
                    | "Object"
                    | "Reflect"
                    | "Proxy"
                    | "Symbol"
                    | "TypeError"
                    | "Array"
                    | "Map"
                    | "Set"
                    | "Function"
            ) {
                continue;
            }
            return None;
        };
        let location = (t.0 == Ty::Binding).then(|| t.1.clone());
        let value = if let Some(id) = &location { st.lexical.get(id)? } else { t };
        let integer = value.0 == Ty::Integer;
        let value = if integer { value.1.clone() } else { value.js().ok()? };
        obs.captures.insert(name, Capture { location, value, integer });
    }
    Some(())
}

impl Builder {
    pub(super) fn observe_handlers(&mut self, st: &State) {
        let mut layout = Layout::default();
        layout.unsupported = self.record_handlers(st, &mut layout).is_none();
        let encoded = serde_json::to_string(&layout).expect("serializable proxy observations");
        let _ = writeln!(self.script, ";@layout {encoded}");
    }

    fn record_handlers(&self, st: &State, layout: &mut Layout) -> Option<()> {
        for (owner, shape) in &st.shapes {
            layout.nodes.push(shape.observation(owner, &self.methods));
        }
        for (owner, p) in &self.proxies {
            let mut obs = Observation {
                owner: owner.clone(),
                kind: "proxy".into(),
                edges: BTreeMap::from([("target".into(), p.target.js().ok()?)]),
                ..Observation::default()
            };
            if let Some(h) = &p.handler {
                if h.0 == Ty::Opaque {
                    return None;
                }
                obs.edges.insert("handler".into(), h.js().ok()?);
            }
            for (name, &trap) in &p.traps {
                observe_code(&mut obs, st, p.file, trap, name, &p.captures)?;
            }
            if let Some(callable) = p.callable {
                observe_code(&mut obs, st, p.file, callable, "target", &p.captures)?;
            }
            layout.nodes.push(obs);
        }
        for m in &self.methods {
            if m.value.0 == Ty::ForeignAccessor || self.opaque_functions.contains(&m.node) {
                return None;
            }
            let mut obs = Observation {
                owner: m.value.js().ok()?,
                kind: "callable".into(),
                ..Observation::default()
            };
            observe_code(&mut obs, st, m.file, m.node, "call", &m.captures)?;
            // The generated parser removes a leading strict directive.
            if let Some(body) = self.compiled.iter().find(|body| body.node == m.node) {
                obs.code.insert("generatedStrict".into(), body.strict.to_string());
            }
            layout.nodes.push(obs);
        }
        for (owner, (p, r)) in &self.handles {
            layout.nodes.push(Observation {
                owner: owner.clone(),
                kind: "handle".into(),
                edges: BTreeMap::from([
                    ("proxy".into(), p.js().ok()?),
                    ("revoke".into(), r.js().ok()?),
                ]),
                ..Observation::default()
            });
        }
        for (owner, p) in &self.revokers {
            layout.nodes.push(Observation {
                owner: owner.clone(),
                kind: "revoker".into(),
                edges: BTreeMap::from([("proxy".into(), p.js().ok()?)]),
                ..Observation::default()
            });
        }
        for (symbol, description) in &self.symbols {
            layout.nodes.push(Observation {
                owner: symbol.clone(),
                kind: "symbol".into(),
                edges: BTreeMap::from([("description".into(), description.clone())]),
                ..Observation::default()
            });
        }
        // The builder retains dispatch information from sibling branches.
        // A closure allocated on an inactive path has no state on this exit.
        for n in &mut layout.nodes {
            n.guard = self.allocation_paths.get(&n.owner).cloned();
        }
        Some(())
    }

    pub(super) fn handle_part(&self, h: &Term, key: &str) -> Result<Term> {
        let (p, r) = self.handles.get(&h.1).ok_or("expected revocable proxy handle")?;
        match key {
            "proxy" => Ok(p.clone()),
            "revoke" => Ok(r.clone()),
            _ => Err("unknown revocable property".into()),
        }
    }
    pub(super) fn capture(&mut self, name: &str, v: &Term) {
        let proxy = match v.0 {
            Ty::Proxy => v,
            Ty::Handle => &self.handles[&v.1].0,
            Ty::Revoker => &self.revokers[&v.1],
            _ => return,
        };
        // Later const declarations in the same function scope become
        // visible only after their initializers have run.
        if self.scope.len() == 1 {
            for p in self.proxies.values_mut() {
                p.captures.entry(name.into()).or_insert_with(|| v.clone());
            }
            for m in &mut self.methods {
                if m.node.kind() == Kind::FunctionDeclaration {
                    continue;
                }
                m.captures.entry(name.into()).or_insert_with(|| v.clone());
            }
        }
        if let Some(p) = self.proxies.get_mut(&proxy.1) {
            p.captures.insert(name.into(), v.clone());
        }
    }
    pub(super) fn bind_handle(
        &mut self,
        st: &mut State,
        pattern: P<Node>,
        h: &Term,
        capture: bool,
    ) -> Result<()> {
        if h.0 != Ty::Handle {
            return Err("expected revocable handle".into());
        }
        for e in pattern.as_binding_pattern().elements().nodes() {
            if e.kind() != Kind::BindingElement {
                return Err("expected proxy binding".into());
            }
            let b = e.as_binding_element();
            if b.initializer().is_some() || b.dot_dot_dot_token().is_some() {
                return Err("unsupported revocable binding".into());
            }
            let name = b.name().ok_or("missing proxy binding")?;
            let id = ident(name)?;
            check_binding(&id)?;
            let value = self.handle_part(h, &ident(b.property_name().unwrap_or(name))?)?;
            if capture {
                self.capture(&id, &value);
            }
            if st.env.insert(id, value).is_some() {
                return Err("shadowed proxy binding".into());
            }
        }
        Ok(())
    }
    pub(super) fn revoked(&self, st: &State, p: &Term) -> Result<Term> {
        if p.0 != Ty::Proxy {
            return Err("expected a local Proxy".into());
        }
        let flag = if self.revokers.values().any(|v| v.1 == p.1) {
            format!("(= (select {} undef) (bit true))", st.cells(p))
        } else {
            "false".into()
        };
        Ok(Term(Ty::Bool, flag))
    }
    fn proxy_name(&self, st: &State, n: P<Node>) -> Option<Term> {
        if n.kind() == Kind::PropertyAccessExpression {
            let p = n.as_property_access_expression();
            let h = st.binding(&ident(p.expression()).ok()?)?;
            if h.0 == Ty::Handle && ident(p.name()).ok()? == "proxy" {
                return self.handle_part(h, "proxy").ok();
            }
            return None;
        }
        let id = if n.kind() == Kind::ThisKeyword { "this".to_owned() } else { ident(n).ok()? };
        st.binding(&id).filter(|v| v.0 == Ty::Proxy).cloned()
    }
    pub(super) fn symbol_new(
        &mut self,
        st: &State,
        args: &[P<Node>],
        registry: bool,
    ) -> Result<Term> {
        let key = match args {
            [arg] => {
                let k = self.expr(st, *arg)?.js()?;
                self.check(st, &format!("((_ is txt) {k})"));
                k
            }
            [] if !registry => String::new(),
            _ => {
                return Err(
                    "expected an optional string description or a string registry key".into()
                );
            }
        };
        if registry {
            return Ok(Term(Ty::Js, format!("(registered (sv {key}))")));
        }
        let id = self.arbitrary("Int");
        let s = format!("(sym {id})");
        if crate::smt::recording() {
            let _ = writeln!(self.script, ";@couple {id} symbol\n;@fresh");
            self.allocation_paths.insert(s.clone(), st.path.clone());
        }
        for (old, _) in &self.symbols {
            let _ = writeln!(self.script, "(assert (distinct {old} {s}))");
        }
        for v in st.env.values().chain(st.lexical.values()).chain(self.entry.env.values()) {
            if matches!(v.0, Ty::Js | Ty::Key) {
                let _ = writeln!(self.script, "(assert (distinct {} {s}))", v.1);
            }
        }
        if crate::smt::recording() {
            self.script.push_str(";@endFresh\n");
        }
        let description = if key.is_empty() { "undef".into() } else { key };
        self.symbols.push((s.clone(), description));
        Ok(Term(Ty::Js, s))
    }
    fn revoke(&mut self, st: &mut State, revoker: &Term, args: &[P<Node>]) -> Result<Term> {
        if !args.is_empty() {
            return Err("expected revoke()".into());
        }
        let p = self.revokers.get(&revoker.1).ok_or("lost revoker identity")?.clone();
        self.update(st, &p, "((as const Cells) (bit true))", "0");
        Ok(missing())
    }
    fn proxy_new(&mut self, st: &mut State, args: &[P<Node>]) -> Result<Term> {
        fn live_handler(n: P<Node>) -> bool {
            matches!(n.kind(), Kind::ThisKeyword | Kind::GetAccessor | Kind::SetAccessor)
                || n.for_each_child(&mut live_handler)
        }
        let [source, handler] = args else {
            return Err("expected Proxy(target, handler)".into());
        };
        let live = if handler.kind() == Kind::ObjectLiteralExpression {
            if live_handler(*handler)
                || handler.as_object_literal_expression().properties().nodes().iter().any(|p| {
                    p.kind() == Kind::ShorthandPropertyAssignment
                        || (p.kind() == Kind::PropertyAssignment
                            && (p.as_property_assignment().initializer().kind()
                                == Kind::Identifier
                                || super::generated::constructor(
                                    p.as_property_assignment().initializer(),
                                )
                                .is_some()))
                })
            {
                Some(self.dynamic_literal(st, *handler)?)
            } else {
                None
            }
        } else {
            let h = self.expr(st, *handler)?;
            if !matches!(h.0, Ty::Dynamic | Ty::Opaque | Ty::External) {
                return Err("expected an inline handler or local ProxyHandler".into());
            }
            Some(h)
        };
        let target = match source.kind() {
            Kind::FunctionExpression
                if source.modifiers().is_none()
                    && source.as_function_expression().asterisk_token().is_none() =>
            {
                self.allocate(st, Ty::Callable, "((as const Cells) hole)", "0")
            }
            Kind::ObjectLiteralExpression => self.record_literal(st, *source)?,
            _ => self.receiver(st, *source, "field")?,
        };
        if !matches!(target.0, Ty::Record | Ty::External | Ty::Dynamic | Ty::Callable) {
            return Err("unsupported proxy target".into());
        }
        let mut traps = BTreeMap::new();
        if live.is_none() {
            for &member in handler.as_object_literal_expression().properties().nodes() {
                let trap = match member.kind() {
                    Kind::MethodDeclaration
                        if member.as_method_declaration().asterisk_token().is_none() =>
                    {
                        member
                    }
                    Kind::PropertyAssignment => member.as_property_assignment().initializer(),
                    _ => return Err("expected synchronous proxy methods".into()),
                };
                let name = ident(member.name().ok_or("missing trap name")?)?;
                let callable = matches!(name.as_str(), "apply" | "construct");
                if callable != (target.0 == Ty::Callable)
                    || !TRAPS.contains(&name.as_str())
                    || !matches!(trap.kind(), Kind::ArrowFunction | Kind::MethodDeclaration)
                    || trap.modifiers().is_some()
                    || traps.insert(name, trap).is_some()
                {
                    return Err("unsupported or duplicate symbolic proxy trap".into());
                }
            }
        }
        let proxy = self.allocate(st, Ty::Proxy, "((as const Cells) hole)", "0");
        // Mutable lexical bindings capture their location, not the current value.
        let captures = st
            .env
            .iter()
            .filter(|(name, v)| self.capturable(name, v))
            .map(|(name, v)| (name.clone(), v.clone()))
            .collect();
        self.proxies.insert(
            proxy.1.clone(),
            Proxy {
                file: self.file,
                target,
                handler: live,
                captures,
                traps,
                callable: (source.kind() == Kind::FunctionExpression).then_some(*source),
            },
        );
        Ok(proxy)
    }
    fn execute_trap(
        &mut self,
        st: &mut State,
        receiver: &Term,
        trap: P<Node>,
        args: &[Term],
        method: Option<usize>,
    ) -> Result<Term> {
        // Expand a complete re-entry. A further cycle is a proof
        // obligation, never an assumed successful return.
        if self.active_traps.iter().filter(|(id, t)| id == &receiver.1 && *t == trap).count() >= 2
            && !annotations_for_node(self.file, trap)
                .iter()
                .any(|a| a.kind == AnnotationKind::Decreases)
        {
            self.check(st, "false");
            st.path = "false".into();
            return Ok(missing());
        }
        let mut local = st.clone();
        if let Some(i) = method {
            local.env.clone_from(&self.methods[i].captures);
            if trap.kind() != Kind::ArrowFunction {
                local.env.insert("this".into(), self.proxies[&receiver.1].handler.clone().unwrap());
            }
        } else {
            local.env.clone_from(&self.proxies[&receiver.1].captures);
        }
        for p in trap.parameters() {
            local.env.remove(&ident(p.as_parameter_declaration().name())?);
        }
        for (i, p) in trap.parameters().iter().enumerate() {
            let param = p.as_parameter_declaration();
            let id = ident(param.name())?;
            check_binding(&id)?;
            if param.initializer().is_some()
                || param.dot_dot_dot_token().is_some()
                || local.env.insert(id, args.get(i).cloned().unwrap_or_else(missing)).is_some()
            {
                return Err("invalid symbolic trap parameter".into());
            }
        }
        let body = trap.body().ok_or("missing trap body")?;
        let captures =
            method.map_or(&self.proxies[&receiver.1].captures, |i| &self.methods[i].captures);
        if captures.iter().any(|(name, v)| v.0 != Ty::Binding && assigned(body, name)) {
            return Err("cannot assign a captured proxy binding".into());
        }
        let anns = annotations_for_node(self.file, trap);
        if anns.iter().any(|a| a.kind == AnnotationKind::Decreases) {
            if trap.kind() == Kind::FunctionDeclaration {
                return Err("use a measured method for trap induction".into());
            }
            let measures =
                anns.iter().filter(|a| a.kind == AnnotationKind::Decreases).collect::<Vec<_>>();
            let [measure] = measures.as_slice() else {
                return Err("expected one @decreases on recursive trap".into());
            };
            let op = ident(trap.name().ok_or("expected an annotated method")?)?;
            if (matches!(op.as_str(), "get" | "set")
                && args.last().is_none_or(|a| a.1 != receiver.1))
                || trap.parameters().len() > args.len()
                || local.env.iter().any(|(name, v)| v.0 != Ty::Binding && assigned(body, name))
                || anns.iter().any(|a| {
                    !matches!(
                        a.kind,
                        AnnotationKind::Requires
                            | AnnotationKind::Ensures
                            | AnnotationKind::Decreases
                            | AnnotationKind::Signals
                    )
                })
            {
                return Err("expected stable trap bindings and original receiver".into());
            }
            let posts = anns
                .iter()
                .filter(|a| a.kind == AnnotationKind::Ensures)
                .map(|a| formula(&a.text))
                .collect::<Result<Vec<_>>>()?;
            if posts.is_empty() {
                return Err("recursive trap needs @ensures".into());
            }
            let outer = std::mem::replace(&mut self.entry, local.clone());
            self.spec = true;
            let pre = anns
                .iter()
                .filter(|a| a.kind == AnnotationKind::Requires)
                .map(|a| formula(&a.text))
                .collect::<Result<Vec<_>>>()?;
            for &req in &pre {
                let ok = self.cond(&local, req)?;
                self.check(&local, &ok);
                local.path = self.define("Bool", &format!("(and {} {ok})", local.path));
            }
            let next = self.measure(&local, &measure.text)?;
            if let Some(previous) = &self.trap_rank {
                self.check(&local, &format!("(< {next} {previous})"));
            }
            if self.trap_layouts.is_empty() {
                self.method_bound = self.methods.len();
            }
            let template = self.fresh_sites(&local, trap)?;
            self.fresh.push(template);
            if !self.stable_layout(&local) {
                return Err("recursive dispatch needs a finite set of stable methods".into());
            }
            if !self.trap_layouts.iter().any(|(id, t, layout)| {
                id == &receiver.1
                    && *t == trap
                    && self.same_layout(layout, &local.shapes, self.method_bound)
            }) {
                // Quantify over fresh arguments of the internal method, keeping
                // the proxy, target and immutable captures at their addresses.
                let mut head = local.clone();
                self.forget_bindings(&mut head);
                head.links = self.arbitrary("Links");
                head.heap = self.arbitrary("Heap");
                head.sizes = self.arbitrary("Sizes");
                head.base_order = self.arbitrary("Order");
                head.order = "unstamped".into();
                head.path = format!("(not {})", self.revoked(&head, receiver)?.1);
                for (i, p) in trap.parameters().iter().enumerate().skip(1) {
                    let name = ident(p.as_parameter_declaration().name())?;
                    let v = self.arbitrary("V");
                    let (ty, domain) = match (op.as_str(), i) {
                        ("get" | "construct", 2) | ("set", 3) => continue,
                        ("apply", 2) | ("construct", 1) => {
                            let size = format!("(select {} (addr {v}))", head.sizes);
                            (
                                Ty::Array,
                                format!(
                                    "(and ((_ is obj) {v}) (= (kind (addr {v})) 1) (<= 0 {size} 4294967295))"
                                ),
                            )
                        }
                        ("defineProperty", 2) => {
                            (Ty::Record, format!("(and ((_ is obj) {v}) (= (kind (addr {v})) 4))"))
                        }
                        ("setPrototypeOf", 1) => {
                            (Ty::Js, format!("(or (= {v} nil) ((_ is obj) {v}))"))
                        }
                        ("apply", 1) | ("set", 2) => (Ty::Js, format!("(data {v})")),
                        _ => (Ty::Key, Self::data_key(&v)),
                    };
                    head.path = self.define("Bool", &format!("(and {} {domain})", head.path));
                    head.env.insert(name, Term(ty, v));
                }
                self.entry = head.clone();
                for &req in &pre {
                    let ok = self.cond(&head, req)?;
                    head.path = self.define("Bool", &format!("(and {} {ok})", head.path));
                }
                let rank = self.measure(&head, &measure.text)?;
                let previous = self.trap_rank.replace(rank);
                let mark = self.errors.len();
                self.trap_layouts.push((receiver.1.clone(), trap, head.shapes.clone()));
                self.active_traps.push((receiver.1.clone(), trap));
                let old_post = std::mem::replace(&mut self.post, posts);
                self.exits.push(Vec::new());
                self.spec = false;
                for exit in self.block(head, body)? {
                    self.finish(exit, missing())?;
                }
                let exits = self.exits.pop().unwrap();
                self.trap_layouts.pop();
                self.spec = true;
                let entry = self.entry.clone();
                self.check_methods(&entry, &exits, &anns, AnnotationKind::Ensures)?;
                let errors = self.errors.split_off(mark);
                self.check_methods(&entry, &errors, &anns, AnnotationKind::Signals)?;
                self.errors.extend(errors);
                self.post = old_post;
                self.active_traps.pop();
                self.trap_rank = previous;
                self.check_signals(mark, &anns)?;
                self.spec = true;
                self.entry = local.clone();
            }
            let result = self.apply_summary(st, local, &anns, outer);
            self.fresh.pop();
            return result;
        }
        self.run_callback(st, local, receiver, trap, &anns)
    }
    pub(super) fn data_key(value: &str) -> String {
        let mut out = format!("(or (symbolKey {value}) (and ((_ is txt) {value})");
        for name in super::super::finite::PROTOTYPE_NAMES {
            let _ = write!(out, " (distinct {value} {})", text_key(name));
        }
        out.push_str("))");
        out
    }
    pub(super) fn property_key(&mut self, st: &State, n: P<Node>) -> Result<Term> {
        let mut v = self.expr(st, n)?;
        if n.kind() == Kind::StringLiteral {
            super::super::finite::field_key(super::string_literal_value(n).ok_or("missing key")?)?;
            v.0 = Ty::Key;
        }
        if v.0 != Ty::Key {
            let key = v.js()?;
            self.check(st, &Self::data_key(&key));
            v = Term(Ty::Key, key);
        }
        Ok(v)
    }
    pub(super) fn forward(
        &mut self,
        st: &mut State,
        target: &Term,
        op: &str,
        args: &[Term],
    ) -> Result<Term> {
        if target.0 == Ty::External {
            return self.external_op(st, target, op, args);
        }
        if matches!(target.0, Ty::Dynamic | Ty::Opaque) {
            return self.object_op(st, target, op, args);
        }
        if target.0 != Ty::Record {
            return Err("expected a plain record for Reflect forwarding".into());
        }
        if op == "getPrototypeOf" {
            return Ok(Term(Ty::Intrinsic, "(obj objectProto)".into()));
        }
        let Some(k) = args.first().filter(|k| k.0 == Ty::Key) else {
            return Err(format!("unsupported Reflect forwarding for {op}"));
        };
        let cells = st.cells(target);
        let key = &k.1;
        match (op, args) {
            ("get", [_] | [_, _]) => Ok(Term(Ty::Js, format!("(readCell (select {cells} {key}))"))),
            ("has", [_]) => Ok(Term(Ty::Bool, format!("(distinct (select {cells} {key}) hole)"))),
            ("set", [_, _] | [_, _, _]) | ("deleteProperty", [_]) => {
                if let Some(receiver) = args.get(2) {
                    return self.own_write(st, receiver, key, &args[1]);
                }
                let v = if op == "set" { args[1].js()? } else { "hole".into() };
                self.update(st, target, &format!("(store {cells} {key} {v})"), &st.size(target));
                Ok(Term(Ty::Bool, "true".into()))
            }
            _ => Err(format!("unsupported Reflect forwarding for {op}")),
        }
    }
    fn copied_list(&mut self, st: &mut State, v: &Term, keys: bool) -> Result<Term> {
        let raw = v.js()?;
        if v.0 != Ty::Array {
            self.type_guard(st, &format!("((_ is obj) {raw})"));
            self.check(st, &format!("(= (kind (addr {raw})) 1)"));
        }
        let array = Term(Ty::Array, raw);
        let v = &array;
        let i = self.fresh();
        let size = st.size(v);
        let item = st.slot(v, &i);
        let check = if keys {
            let j = self.fresh();
            let other = st.slot(v, &j);
            format!(
                "(and (or ((_ is txt) {item}) (symbolKey {item})) (forall (({j} Int)) (=> (and (< {i} {j}) (< {j} {size})) (distinct {item} {other}))))"
            )
        } else {
            format!("(distinct {item} hole)")
        };
        let valid = format!("(forall (({i} Int)) (=> (and (<= 0 {i}) (< {i} {size})) {check}))");
        if keys {
            self.type_guard(st, &valid);
        } else {
            self.check(st, &valid);
        }
        let out = self.allocate(st, Ty::Array, &st.cells(v), &size);
        self.assume(&format!("(distinct {} {})", out.1, v.1));
        Ok(out)
    }
    fn descriptor_copy(&mut self, st: &mut State, desc: &Term, output: bool) -> Result<Term> {
        if desc.0 != Ty::Record {
            return Err("expected complete configurable data descriptor".into());
        }
        let fields = st.cells(desc);
        let mut copy = "((as const Cells) hole)".to_owned();
        for key in ["get", "set"] {
            self.check(st, &format!("(= (select {fields} {}) hole)", text_key(key)));
        }
        for key in ["value", "enumerable", "configurable", "writable"] {
            let name = text_key(key);
            let value = format!("(select {fields} {name})");
            let check = match key {
                "value" => format!("(distinct {value} hole)"),
                _ => format!("((_ is bit) {value})"),
            };
            self.check(st, &check);
            if output && key == "configurable" {
                self.type_guard(st, &format!("(= {value} (bit true))"));
            }
            copy = format!("(store {copy} {name} {value})");
        }
        let out = self.allocate(st, Ty::Record, &copy, "0");
        self.assume(&format!("(distinct {} {})", out.1, desc.1));
        Ok(out)
    }
    // Only trivial, unannotated forwarding is eligible. A real handler
    // must keep its own lexical environment and exceptional completions.
    pub(super) fn transparent_target(
        &mut self,
        st: &mut State,
        r: &Term,
        op: &str,
    ) -> Result<Option<(Term, bool)>> {
        let p = self.proxies.get(&r.1).ok_or("lost exotic prototype")?;
        let explicit = p.traps.contains_key(op);
        if p.handler.is_some() || !matches!(op, "get" | "set" | "has") {
            return Ok(None);
        }
        if let Some(&trap) = p.traps.get(op) {
            if !annotations_for_node(self.file, trap).is_empty() {
                return Ok(None);
            }
            let mut expr = trap.body().ok_or("missing handler body")?;
            if expr.kind() == Kind::Block {
                let [ret] = expr.as_block().statements().nodes() else {
                    return Ok(None);
                };
                if ret.kind() != Kind::ReturnStatement
                    || !annotations_for_node(self.file, *ret).is_empty()
                {
                    return Ok(None);
                }
                let Some(v) = ret.as_return_statement().expression() else {
                    return Ok(None);
                };
                expr = v;
            }
            if expr.kind() != Kind::CallExpression {
                return Ok(None);
            }
            let call = expr.as_call_expression();
            if call.expression().kind() != Kind::PropertyAccessExpression {
                return Ok(None);
            }
            let callee = call.expression().as_property_access_expression();
            let args = call.arguments().nodes();
            let arity = match op {
                "get" => 3,
                "set" => 4,
                _ => 2,
            };
            if ident(callee.expression()).as_deref() != Ok("Reflect")
                || ident(callee.name()).as_deref() != Ok(op)
                || args.len() != arity
                || trap.parameters().len() != arity
            {
                return Ok(None);
            }
            for (p, a) in trap.parameters().iter().zip(args) {
                let param = p.as_parameter_declaration();
                let name = ident(param.name())?;
                check_binding(&name)?;
                if param.initializer().is_some()
                    || param.dot_dot_dot_token().is_some()
                    || ident(*a).as_deref() != Ok(&name)
                {
                    return Ok(None);
                }
            }
        }
        let target = p.target.clone();
        let revoked = self.revoked(st, r)?.1;
        if revoked != "false" {
            self.type_guard(st, &format!("(not {revoked})"));
        }
        Ok(Some((target, explicit)))
    }
    pub(super) fn dispatch(
        &mut self,
        st: &mut State,
        r: &Term,
        op: &str,
        mut args: Vec<Term>,
    ) -> Result<Term> {
        let revoked = self.revoked(st, r)?.1;
        if revoked != "false" {
            self.type_guard(st, &format!("(not {revoked})"));
        }
        let proxy = self.proxies.get(&r.1).cloned().ok_or("lost symbolic proxy identity")?;
        if op == "get" && args.len() == 1 || op == "set" && args.len() == 2 {
            args.push(r.clone());
        }
        if op == "construct" && args.len() == 1 {
            args.push(r.clone());
        }
        let method = if let Some(h) = &proxy.handler {
            if matches!(op, "apply" | "construct") && proxy.target.0 != Ty::Callable {
                return Err("non-callable proxy".into());
            }
            if h.0 == Ty::Opaque {
                return self.opaque_effect(st, Some(h), op);
            }
            self.handler_method(st, h, op)?
        } else {
            None
        };
        if method.is_some_and(|id| {
            self.methods[id].value.0 == Ty::ForeignAccessor
                || self.opaque_functions.contains(&self.methods[id].node)
        }) {
            return self.opaque_effect(st, None, op);
        }
        let Some(trap) =
            method.map(|i| self.methods[i].node).or_else(|| proxy.traps.get(op).copied())
        else {
            return self.forward(st, &proxy.target, op, &args);
        };
        if op == "setPrototypeOf" {
            let proto = args[0].js()?;
            self.type_guard(st, &format!("(or (= {proto} nil) ((_ is obj) {proto}))"));
        }
        let configurable = if op == "defineProperty" {
            args[1] = self.descriptor_copy(st, &args[1], false)?;
            // A trap may mutate its descriptor copy. The invariant tests
            // the original internal descriptor, captured before dispatch.
            Some(format!(
                "(= (select {} {}) (bit true))",
                st.cells(&args[1]),
                text_key("configurable")
            ))
        } else {
            None
        };
        args.insert(0, proxy.target.clone());
        self.observe(st, &format!("trap.{op}"), &r.1);
        for arg in &args {
            if let Ok(v) = arg.js() {
                self.observe(st, "argument", &v);
            }
        }
        let file = method.map_or(proxy.file, |id| self.methods[id].file);
        let outer_file = std::mem::replace(&mut self.file, file);
        let result = if let Some(id) = method
            && self.chains.contains_key(&id)
        {
            self.execute_chain(st, id, &args)?
        } else {
            self.execute_trap(st, r, trap, &args, method)?
        };
        self.file = outer_file;
        let value = result.js()?;
        self.observe(st, "trap.result", &value);
        // Invariants inspect the target *after* the handler has run.
        let fixed = Self::fixed_accessors(st, &proxy.target)?;
        let mut locked = Vec::new();
        if matches!(
            op,
            "get"
                | "set"
                | "has"
                | "deleteProperty"
                | "defineProperty"
                | "getOwnPropertyDescriptor"
        ) {
            for (key, read, write) in &fixed {
                let hit = format!("(= {} {key})", args[1].1);
                match op {
                    "get" if !read => self.type_guard(st, &format!("(=> {hit} (= {value} undef))")),
                    "getOwnPropertyDescriptor" if &args[1].1 == key => {
                        return self.validate_fixed_descriptor(
                            st,
                            &proxy.target,
                            &args[1],
                            &result,
                        );
                    }
                    "getOwnPropertyDescriptor" => self.check(st, &format!("(not {hit})")),
                    "set" if *write => {}
                    _ => locked.push(hit),
                }
            }
        }
        match op {
            "get" | "apply" => Ok(result),
            "construct" | "getPrototypeOf" => {
                let check = if op == "construct" {
                    format!("((_ is obj) {value})")
                } else {
                    format!("(or (= {value} nil) ((_ is obj) {value}))")
                };
                self.type_guard(st, &check);
                Ok(result)
            }
            "ownKeys" => {
                let out = self.copied_list(st, &result, true)?;
                for (key, _, _) in fixed {
                    let i = self.fresh();
                    self.type_guard(
                        st,
                        &format!(
                            "(exists (({i} Int)) (and (<= 0 {i}) (< {i} {}) (= {} {key})))",
                            st.size(&out),
                            st.slot(&out, &i)
                        ),
                    );
                }
                Ok(out)
            }
            "getOwnPropertyDescriptor" if value == "undef" => Ok(result),
            "getOwnPropertyDescriptor" if result.0 == Ty::Record => {
                self.descriptor_copy(st, &result, true)
            }
            "getOwnPropertyDescriptor" => {
                self.type_guard(st, &format!("(or (= {value} undef) ((_ is obj) {value}))"));
                let mut present = st.clone();
                present.path =
                    self.define("Bool", &format!("(and {} (distinct {value} undef))", st.path));
                self.check(&present, &format!("(= (kind (addr {value})) 4)"));
                let copy =
                    self.descriptor_copy(&mut present, &Term(Ty::Record, value.clone()), true)?;
                let mut absent = st.clone();
                absent.path = self.define("Bool", &format!("(and {} (= {value} undef))", st.path));
                self.join(st, vec![(present, copy), (absent, missing())])
            }
            _ => {
                // Internal methods coerce their trap result with ToBoolean.
                // Opaque primitives can include 0n, whose truthiness is unknown.
                self.check(st, &format!("(not ((_ is opaque) {value}))"));
                let yes = format!(
                    r#"(and (distinct {value} undef nil (bit false) (txt "") (num (_ NaN 11 53)) (num (_ +zero 11 53)) (num (_ -zero 11 53))))"#
                );
                for hit in locked {
                    let required = if op == "has" { yes.clone() } else { format!("(not {yes})") };
                    self.type_guard(st, &format!("(=> {hit} {required})"));
                }
                if let Some(flag) = configurable {
                    self.type_guard(st, &format!("(=> {yes} {flag})"));
                }
                if op == "isExtensible" {
                    self.type_guard(st, &yes);
                }
                if op == "preventExtensions" {
                    self.type_guard(st, &format!("(not {yes})"));
                }
                Ok(Term(Ty::Bool, yes))
            }
        }
    }
    fn reflective(&mut self, st: &mut State, op: &str, args: &[P<Node>]) -> Result<Term> {
        let (target, rest) = args.split_first().ok_or("missing Reflect target")?;
        let r = self.expr(st, *target)?;
        let mut values = Vec::new();
        match (op, rest) {
            ("get" | "has" | "deleteProperty" | "getOwnPropertyDescriptor", [_])
            | ("get" | "set" | "defineProperty", [_, _])
            | ("set", [_, _, _]) => {
                values.push(self.property_key(st, rest[0])?);
                for &arg in &rest[1..] {
                    values.push(self.effect(st, arg)?);
                }
            }
            ("isExtensible" | "preventExtensions" | "ownKeys" | "getPrototypeOf", []) => {}
            ("setPrototypeOf", [arg]) => values.push(self.expr(st, *arg)?),
            ("apply", [this, list]) => {
                values.push(self.expr(st, *this)?);
                let a = self.effect(st, *list)?;
                values.push(self.copied_list(st, &a, false)?);
            }
            ("construct", [list]) => {
                let a = self.effect(st, *list)?;
                values.push(self.copied_list(st, &a, false)?);
            }
            _ => return Err(format!("unsupported Reflect.{op} signature")),
        }
        if r.0 == Ty::Proxy {
            self.dispatch(st, &r, op, values)
        } else {
            self.forward(st, &r, op, &values)
        }
    }
    pub(super) fn proxy_effect(&mut self, st: &mut State, n: P<Node>) -> Result<Option<Term>> {
        let (callee, args, construct) = match n.kind() {
            Kind::CallExpression => {
                let c = n.as_call_expression();
                (c.expression(), c.arguments().nodes(), false)
            }
            Kind::NewExpression => {
                let c = n.as_new_expression();
                (c.expression(), c.arguments().map_or(&[][..], |a| a.nodes()), true)
            }
            Kind::PropertyAccessExpression => {
                let p = n.as_property_access_expression();
                let Some(r) = self.proxy_name(st, p.expression()) else {
                    return Ok(None);
                };
                return self
                    .dispatch(st, &r, "get", vec![Term(Ty::Key, field(p.name())?)])
                    .map(Some);
            }
            Kind::ElementAccessExpression => {
                let p = n.as_element_access_expression();
                let Some(r) = self.proxy_name(st, p.expression()) else {
                    return Ok(None);
                };
                let k = self.property_key(st, p.argument_expression())?;
                return self.dispatch(st, &r, "get", vec![k]).map(Some);
            }
            Kind::BinaryExpression
                if n.as_binary_expression().operator_token().kind() == Kind::InKeyword =>
            {
                let b = n.as_binary_expression();
                let Some(r) = self.proxy_name(st, b.right()) else {
                    return Ok(None);
                };
                let k = self.property_key(st, b.left())?;
                return self.dispatch(st, &r, "has", vec![k]).map(Some);
            }
            Kind::BinaryExpression | Kind::DeleteExpression => {
                let (target, rhs) = if n.kind() == Kind::BinaryExpression {
                    let b = n.as_binary_expression();
                    if b.operator_token().kind() != Kind::EqualsToken {
                        return Ok(None);
                    }
                    (b.left(), Some(b.right()))
                } else {
                    (n.as_delete_expression().expression(), None)
                };
                let (r, k) = match target.kind() {
                    Kind::PropertyAccessExpression => {
                        let p = target.as_property_access_expression();
                        let Some(r) = self.proxy_name(st, p.expression()) else {
                            return Ok(None);
                        };
                        (r, Term(Ty::Key, field(p.name())?))
                    }
                    Kind::ElementAccessExpression => {
                        let p = target.as_element_access_expression();
                        let Some(r) = self.proxy_name(st, p.expression()) else {
                            return Ok(None);
                        };
                        (r, self.property_key(st, p.argument_expression())?)
                    }
                    _ => return Ok(None),
                };
                let (op, values, result) = if let Some(rhs) = rhs {
                    let value = self.effect(st, rhs)?;
                    ("set", vec![k, value.clone()], value)
                } else {
                    ("deleteProperty", vec![k], Term(Ty::Bool, "true".into()))
                };
                let success = self.dispatch(st, &r, op, values)?;
                self.type_guard(st, &success.1);
                return Ok(Some(result));
            }
            _ => return Ok(None),
        };
        if !construct && ident(callee).as_deref() == Ok("Symbol") {
            return self.symbol_new(st, args, false).map(Some);
        }
        if !construct
            && let Ok(id) = ident(callee)
            && let Some(v) = st.binding(&id).cloned()
            && v.0 == Ty::Revoker
        {
            return self.revoke(st, &v, args).map(Some);
        }
        if construct && ident(callee).as_deref() == Ok("Proxy") {
            return self.proxy_new(st, args).map(Some);
        }
        if !construct && callee.kind() == Kind::PropertyAccessExpression {
            let p = callee.as_property_access_expression();
            match (ident(p.expression()).as_deref(), ident(p.name())?.as_str()) {
                (Ok("Proxy"), "revocable") => {
                    let proxy = self.proxy_new(st, args)?;
                    let revoke = self.allocate(st, Ty::Revoker, "((as const Cells) hole)", "0");
                    let h = self.allocate(st, Ty::Handle, "((as const Cells) hole)", "0");
                    self.revokers.insert(revoke.1.clone(), proxy.clone());
                    self.handles.insert(h.1.clone(), (proxy, revoke));
                    return Ok(Some(h));
                }
                (Ok("Symbol"), "for") => return self.symbol_new(st, args, true).map(Some),
                (Ok(id), "revoke") if st.binding(id).is_some_and(|v| v.0 == Ty::Handle) => {
                    let r = self.handle_part(st.binding(id).ok_or("missing handle")?, "revoke")?;
                    return self.revoke(st, &r, args).map(Some);
                }
                _ => {}
            }
            if ident(p.expression()).as_deref() == Ok("Reflect") {
                return self.reflective(st, &ident(p.name())?, args).map(Some);
            }
        }
        if let Some(r) = self.proxy_name(st, callee) {
            let mut cells = "((as const Cells) hole)".to_owned();
            for (i, &arg) in args.iter().enumerate() {
                let x = self.expr(st, arg)?.js()?;
                cells = format!("(store {cells} (idx {i}) {x})");
            }
            let a = self.allocate(st, Ty::Array, &cells, &args.len().to_string());
            let (op, values) = if construct {
                ("construct", vec![a])
            } else {
                let this = if callee.kind() == Kind::PropertyAccessExpression {
                    self.expr(st, callee.as_property_access_expression().expression())?
                } else {
                    missing()
                };
                ("apply", vec![this, a])
            };
            return self.dispatch(st, &r, op, values).map(Some);
        }
        Ok(None)
    }
}
