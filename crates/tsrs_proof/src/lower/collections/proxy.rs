//! Symbolic Proxy operations. Each supported internal method executes its
//! handler in a separate lexical frame over the caller's live stores.
use super::{AnnotationKind, annotations_for_node, assigned, formula};
use super::{Builder, Kind, Node, P, Result, State, Term, Ty, check_binding, field, ident};
use std::collections::BTreeMap;
use std::fmt::Write as _;

#[derive(Clone)]
pub(super) struct Proxy {
    target: Term,
    traps: BTreeMap<String, P<Node>>,
}

fn text_key(s: &str) -> String {
    let mut encoded = String::new();
    for u in s.encode_utf16() {
        let _ = write!(encoded, "{u:04x}");
    }
    format!("(txt \"{encoded}\")")
}

fn missing() -> Term {
    Term(Ty::Js, "undef".into())
}

impl Builder {
    pub(super) fn handle_part(&self, h: &Term, key: &str) -> Result<Term> {
        let (p, r) = self.handles.get(&h.1).ok_or("expected revocable proxy handle")?;
        match key {
            "proxy" => Ok(p.clone()),
            "revoke" => Ok(r.clone()),
            _ => Err("unknown revocable property".into()),
        }
    }
    pub(super) fn bind_handle(&self, st: &mut State, pattern: P<Node>, h: &Term) -> Result<()> {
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
    pub(super) fn catch_revoked(&mut self, st: State, n: P<Node>) -> Result<Vec<State>> {
        let t = n.as_try_statement();
        let c = t.catch_clause().ok_or("expected catch")?.as_catch_clause();
        if t.finally_block().is_some()
            || c.variable_declaration().is_some()
            || self.revoked_errors.is_some()
            || !self.exits.is_empty()
        {
            return Err("use a single catch without a binding or finally for revocation".into());
        }
        let env = st.env.clone();
        self.revoked_errors = Some(Vec::new());
        let mut paths = self.block(st, t.try_block())?;
        for mut err in self.revoked_errors.take().unwrap() {
            err.env.retain(|name, _| env.contains_key(name));
            paths.extend(self.block(err, c.block())?);
        }
        Ok(paths)
    }
    fn proxy_name(&self, st: &State, n: P<Node>) -> Option<Term> {
        if n.kind() == Kind::PropertyAccessExpression {
            let p = n.as_property_access_expression();
            let h = st.env.get(&ident(p.expression()).ok()?)?;
            if h.0 == Ty::Handle && ident(p.name()).ok()? == "proxy" {
                return self.handle_part(h, "proxy").ok();
            }
            return None;
        }
        st.env.get(&ident(n).ok()?).filter(|v| v.0 == Ty::Proxy).cloned()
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
        for old in &self.symbols {
            let _ = writeln!(self.script, "(assert (distinct {old} {s}))");
        }
        for v in st.env.values().chain(self.entry.env.values()) {
            if matches!(v.0, Ty::Js | Ty::Key) {
                let _ = writeln!(self.script, "(assert (distinct {} {s}))", v.1);
            }
        }
        self.symbols.push(s.clone());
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
        let [source, handler] = args else {
            return Err("expected Proxy(target, handler)".into());
        };
        if handler.kind() != Kind::ObjectLiteralExpression {
            return Err("expected an inline Proxy handler".into());
        }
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
        if !matches!(target.0, Ty::Record | Ty::Callable) {
            return Err("unsupported proxy target".into());
        }
        let mut traps = BTreeMap::new();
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
                || !matches!(
                    name.as_str(),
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
                )
                || !matches!(trap.kind(), Kind::ArrowFunction | Kind::MethodDeclaration)
                || trap.modifiers().is_some()
                || traps.insert(name, trap).is_some()
            {
                return Err("unsupported or duplicate symbolic proxy trap".into());
            }
        }
        let proxy = self.allocate(st, Ty::Proxy, "((as const Cells) hole)", "0");
        self.proxies.insert(proxy.1.clone(), Proxy { target, traps });
        Ok(proxy)
    }
    fn execute_trap(
        &mut self,
        st: &mut State,
        receiver: &Term,
        trap: P<Node>,
        args: &[Term],
    ) -> Result<Term> {
        // Expand a complete re-entry. A further cycle is a proof
        // obligation, never an assumed successful return.
        if self.active_traps.iter().filter(|t| t.pos() == trap.pos()).count() >= 2 {
            self.check(st, "false");
            st.path = "false".into();
            return Ok(missing());
        }
        let mut local = st.clone();
        local.env.clear();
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
        let anns = annotations_for_node(self.file, trap);
        if !anns.is_empty() {
            let measures =
                anns.iter().filter(|a| a.kind == AnnotationKind::Decreases).collect::<Vec<_>>();
            let [measure] = measures.as_slice() else {
                return Err("expected one @decreases on recursive get".into());
            };
            if trap.name().and_then(|n| ident(n).ok()).as_deref() != Some("get")
                || args.len() != 3
                || args[2].1 != receiver.1
                || trap.parameters().len() != 3
                || self.revokers.values().any(|v| v.1 == receiver.1)
                || local.env.keys().any(|name| assigned(body, name))
                || anns.iter().any(|a| {
                    !matches!(
                        a.kind,
                        AnnotationKind::Requires
                            | AnnotationKind::Ensures
                            | AnnotationKind::Decreases
                    )
                })
            {
                return Err("expected get(target,key,receiver) with stable bindings and the original nonrevocable receiver".into());
            }
            let posts = anns
                .iter()
                .filter(|a| a.kind == AnnotationKind::Ensures)
                .map(|a| formula(&a.text))
                .collect::<Result<Vec<_>>>()?;
            if posts.is_empty() {
                return Err("recursive get needs @ensures".into());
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
            if let Some((id, previous)) = &self.trap_rank {
                if id != &receiver.1 {
                    return Err("recursive get changed proxy".into());
                }
                self.check(&local, &format!("(< {next} {previous})"));
            } else {
                // Prove one arbitrary invocation, independently of the caller's
                // heap, key and path. Recursive calls use only its contract.
                let mut head = local.clone();
                self.havoc(&mut head, body);
                let key = self.arbitrary("V");
                head.path = Self::data_key(&key);
                let p = trap.parameters()[1].as_parameter_declaration();
                head.env.insert(ident(p.name())?, Term(Ty::Key, key));
                self.entry = head.clone();
                for &req in &pre {
                    let ok = self.cond(&head, req)?;
                    head.path = self.define("Bool", &format!("(and {} {ok})", head.path));
                }
                let rank = self.measure(&head, &measure.text)?;
                self.trap_rank = Some((receiver.1.clone(), rank));
                let old_post = std::mem::replace(&mut self.post, posts);
                self.exits.push(Vec::new());
                self.spec = false;
                for exit in self.block(head, body)? {
                    self.finish(exit, missing())?;
                }
                self.exits.pop();
                self.post = old_post;
                self.trap_rank = None;
                self.spec = true;
                self.entry = local.clone();
            }
            return self.apply_summary(st, local, &anns, outer);
        }
        self.active_traps.push(trap);
        let post = std::mem::take(&mut self.post);
        self.exits.push(Vec::new());
        if body.kind() == Kind::Block {
            for exit in self.block(local, body)? {
                self.finish(exit, missing())?;
            }
        } else {
            let value = self.effect(&mut local, body)?;
            self.finish(local, value)?;
        }
        let exits = self.exits.pop().ok_or("missing trap frame")?;
        self.post = post;
        self.active_traps.pop();
        self.join(st, exits)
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
    fn forward(&mut self, st: &mut State, target: &Term, op: &str, args: &[Term]) -> Result<Term> {
        if target.0 != Ty::Record {
            return Err("expected a plain record for Reflect forwarding".into());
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
                if let Some(receiver) = args.get(2)
                    && receiver.1 != target.1
                {
                    let p =
                        self.proxies.get(&receiver.1).ok_or("unsupported Reflect.set receiver")?;
                    if p.target.1 != target.1
                        || p.traps.contains_key("defineProperty")
                        || p.traps.contains_key("getOwnPropertyDescriptor")
                    {
                        return Err("Reflect.set requires ordinary receiver descriptors".into());
                    }
                }
                let v = if op == "set" { args[1].js()? } else { "hole".into() };
                self.update(st, target, &format!("(store {cells} {key} {v})"), &st.size(target));
                Ok(Term(Ty::Bool, "true".into()))
            }
            _ => Err(format!("unsupported Reflect forwarding for {op}")),
        }
    }
    fn copied_list(&mut self, st: &mut State, v: &Term, keys: bool) -> Result<Term> {
        if v.0 != Ty::Array {
            return Err("expected dense array for Proxy operation".into());
        }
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
        self.check(
            st,
            &format!("(forall (({i} Int)) (=> (and (<= 0 {i}) (< {i} {size})) {check}))"),
        );
        let out = self.allocate(st, Ty::Array, &st.cells(v), &size);
        self.assume(&format!("(distinct {} {})", out.1, v.1));
        Ok(out)
    }
    fn descriptor_copy(&mut self, st: &mut State, desc: &Term) -> Result<Term> {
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
                "configurable" => format!("(= {value} (bit true))"),
                _ => format!("((_ is bit) {value})"),
            };
            self.check(st, &check);
            copy = format!("(store {copy} {name} {value})");
        }
        let out = self.allocate(st, Ty::Record, &copy, "0");
        self.assume(&format!("(distinct {} {})", out.1, desc.1));
        Ok(out)
    }
    fn dispatch(
        &mut self,
        st: &mut State,
        r: &Term,
        op: &str,
        mut args: Vec<Term>,
    ) -> Result<Term> {
        let revoked = self.revoked(st, r)?.1;
        if revoked != "false" {
            if self.exits.is_empty()
                && let Some(errors) = self.revoked_errors.as_mut()
            {
                let mut err = st.clone();
                err.path = format!("(and {} {revoked})", st.path);
                errors.push(err);
                st.path = self.define("Bool", &format!("(and {} (not {revoked}))", st.path));
            } else {
                self.check(st, &format!("(not {revoked})"));
            }
        }
        let proxy = self.proxies.get(&r.1).cloned().ok_or("lost symbolic proxy identity")?;
        if op == "get" && args.len() == 1 || op == "set" && args.len() == 2 {
            args.push(r.clone());
        }
        if op == "construct" && args.len() == 1 {
            args.push(r.clone());
        }
        let Some(&trap) = proxy.traps.get(op) else {
            return self.forward(st, &proxy.target, op, &args);
        };
        if op == "setPrototypeOf" {
            let proto = args[0].js()?;
            self.check(st, &format!("(or (= {proto} nil) ((_ is obj) {proto}))"));
        }
        if op == "defineProperty" {
            args[1] = self.descriptor_copy(st, &args[1])?;
        }
        args.insert(0, proxy.target);
        let result = self.execute_trap(st, r, trap, &args)?;
        let value = result.js()?;
        match op {
            "get" | "apply" => Ok(result),
            "construct" | "getPrototypeOf" => {
                let check = if op == "construct" {
                    format!("((_ is obj) {value})")
                } else {
                    format!("(or (= {value} nil) ((_ is obj) {value}))")
                };
                self.check(st, &check);
                Ok(result)
            }
            "ownKeys" => self.copied_list(st, &result, true),
            "getOwnPropertyDescriptor" if value == "undef" => Ok(result),
            "getOwnPropertyDescriptor" => self.descriptor_copy(st, &result),
            _ => {
                // Internal methods coerce their trap result with ToBoolean.
                // Opaque primitives can include 0n, whose truthiness is unknown.
                self.check(st, &format!("(not ((_ is opaque) {value}))"));
                let yes = format!(
                    r#"(and (distinct {value} undef nil (bit false) (txt "") (num (_ NaN 11 53)) (num (_ +zero 11 53)) (num (_ -zero 11 53))))"#
                );
                if op == "isExtensible" {
                    self.check(st, &yes);
                }
                if op == "preventExtensions" {
                    self.check(st, &format!("(not {yes})"));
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
                self.check(st, &success.1);
                return Ok(Some(result));
            }
            _ => return Ok(None),
        };
        if !construct && ident(callee).as_deref() == Ok("Symbol") {
            return self.symbol_new(st, args, false).map(Some);
        }
        if !construct
            && let Ok(id) = ident(callee)
            && let Some(v) = st.env.get(&id).cloned()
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
                (Ok(id), "revoke") if st.env.get(id).is_some_and(|v| v.0 == Ty::Handle) => {
                    let r = self.handle_part(&st.env[id], "revoke")?;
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
