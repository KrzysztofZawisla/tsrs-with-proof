//! Local property descriptors and prototype links are indexed by object
//! identity. Data values themselves always live in the shared SMT heap.
use super::{
    Builder, Kind, Node, P, Result, State, Term, Ty, check_binding, field, ident, proxy::text_key,
};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Shape {
    parent: Term,
    methods: BTreeMap<String, usize>,
    locked: BTreeSet<String>,
    enumerable: BTreeSet<String>,
    access: BTreeMap<String, (Option<usize>, Option<usize>)>,
}
impl Shape {
    // The heap contains data cells; accessor functions and descriptor bits
    // live in the dispatch table. Record their *callable object values*
    // rather than unstable indices into the lowerer's method vector.
    pub(super) fn observation(
        &self,
        owner: &str,
        methods: &[Method],
    ) -> crate::smt::proxy_product::Node {
        use crate::smt::proxy_product::{Descriptor, Node as Observation};
        let value = |id: usize| methods[id].value.1.clone();
        // All ordinary data fields in this fragment have default attributes.
        // Their presence is represented by the cell rather than by a shape
        // entry, including after a computed write or delete.
        let keys = self.access.keys().chain(self.methods.keys()).collect::<BTreeSet<_>>();
        let descriptors = keys
            .into_iter()
            .map(|key| {
                let (get, set) = self.access.get(key).copied().unwrap_or_default();
                Descriptor {
                    key: key.clone(),
                    locked: self.locked.contains(key),
                    enumerable: self.enumerable.contains(key),
                    accessor: self.access.contains_key(key),
                    getter: get.map(value),
                    setter: set.map(value),
                    method: self.methods.get(key).copied().map(value),
                }
            })
            .collect();
        Observation {
            owner: owner.to_owned(),
            kind: "shape".into(),
            edges: BTreeMap::from([("prototype".into(), self.parent.1.clone())]),
            descriptors,
            ..Observation::default()
        }
    }
}
// A site denotes code and invariant captures, never a shared function
// identity. Each evaluation and each summarized exit allocates anew.
pub(super) struct Fresh {
    file: P<super::SourceFile>,
    chain: Option<(usize, super::chain::Chain)>,
    start: usize,
    locals: BTreeSet<String>,
    handler: Term,
    key: String,
    node: P<Node>,
    captures: BTreeMap<String, Term>,
}
pub(super) struct Method {
    pub(super) file: P<super::SourceFile>,
    pub(super) node: P<Node>,
    pub(super) captures: BTreeMap<String, Term>,
    pub(super) value: Term,
}
fn intrinsic() -> Term {
    Term(Ty::Intrinsic, "(obj objectProto)".into())
}
fn yes() -> Term {
    Term(Ty::Bool, "true".into())
}
fn missing() -> Term {
    Term(Ty::Js, "undef".into())
}
fn shape<'a>(st: &'a State, obj: &Term) -> Result<&'a Shape> {
    st.shapes.get(&obj.1).ok_or_else(|| "unknown object descriptors after heap abstraction".into())
}
fn local(st: &State, n: P<Node>) -> Option<Term> {
    let id = if n.kind() == Kind::ThisKeyword { "this".to_owned() } else { ident(n).ok()? };
    st.binding(&id).filter(|v| matches!(v.0, Ty::Dynamic | Ty::External | Ty::Opaque)).cloned()
}
fn valid_parent(v: &Term) -> bool {
    matches!(v.0, Ty::External | Ty::Intrinsic | Ty::Record | Ty::Dynamic | Ty::Proxy)
        || v.1 == "nil"
}
impl Builder {
    fn method(&mut self, st: &mut State, n: P<Node>) -> Result<usize> {
        if n.modifiers().is_some()
            || !matches!(
                n.kind(),
                Kind::GetAccessor
                    | Kind::SetAccessor
                    | Kind::MethodDeclaration
                    | Kind::ArrowFunction
                    | Kind::FunctionExpression
            )
            || (n.kind() == Kind::MethodDeclaration
                && n.as_method_declaration().asterisk_token().is_some())
            || (n.kind() == Kind::FunctionExpression
                && n.as_function_expression().asterisk_token().is_some())
        {
            return Err("expected synchronous local method".into());
        }
        let mut captures: BTreeMap<_, _> = st
            .env
            .iter()
            .filter(|(name, v)| self.capturable(name, v))
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect();
        if let Some(site) = self.fresh.last().into_iter().flatten().find(|f| f.node == n) {
            if let Some((previous, chain)) = &site.chain {
                if chain.cycle.is_none()
                    && st.binding(&chain.link) != Some(&self.methods[*previous].value)
                {
                    return Err("unexpected predecessor binding".into());
                }
                self.chains.insert(self.methods.len(), chain.clone());
            }
            captures.retain(|name, _| site.captures.contains_key(name));
            if captures != site.captures {
                return Err("changing trap captures".into());
            }
            // Promote immutable parameters and locals on first capture.
            // Reuse a let location when another closure already owns it.
            let locals = site.locals.clone();
            for name in locals {
                let mut value =
                    st.env.get(&name).cloned().ok_or("capture before initialization")?;
                if value.0 != Ty::Binding {
                    let id = self.fresh();
                    st.lexical.insert(id.clone(), value);
                    value = Term(Ty::Binding, id);
                    st.env.insert(name.clone(), value.clone());
                }
                captures.insert(name, value);
            }
        }
        let value = self.allocate(st, Ty::Callable, "((as const Cells) hole)", "0");
        self.methods.push(Method { file: self.file, node: n, captures, value });
        Ok(self.methods.len() - 1)
    }
    pub(super) fn uses_descriptors(&self, name: &str) -> bool {
        fn visit(n: P<Node>, name: &str) -> bool {
            if n.kind() == Kind::NewExpression {
                let new = n.as_new_expression();
                if ident(new.expression()).as_deref() == Ok("Proxy")
                    && new.arguments().is_some_and(|args| {
                        args.nodes().get(1).is_some_and(|a| ident(*a).as_deref() == Ok(name))
                    })
                {
                    return true;
                }
            }
            if n.kind() == Kind::CallExpression {
                let c = n.as_call_expression();
                if c.expression().kind() == Kind::PropertyAccessExpression {
                    let p = c.expression().as_property_access_expression();
                    if matches!(ident(p.expression()).as_deref(), Ok("Object" | "Reflect"))
                        && matches!(
                            ident(p.name()).as_deref(),
                            Ok("setPrototypeOf" | "defineProperty")
                        )
                        && c.arguments()
                            .nodes()
                            .first()
                            .is_some_and(|a| ident(*a).as_deref() == Ok(name))
                    {
                        return true;
                    }
                }
            }
            n.for_each_child(&mut |c| visit(c, name))
        }
        self.scope.last().is_some_and(|&n| visit(n, name))
    }
    fn create_local(&mut self, st: &mut State, parent: Term) -> Result<Term> {
        if !valid_parent(&parent) {
            return Err("expected a local prototype, plain record or null".into());
        }
        let obj = self.allocate(st, Ty::Dynamic, "((as const Cells) hole)", "0");
        st.shapes.insert(
            obj.1.clone(),
            Shape {
                parent,
                methods: BTreeMap::new(),
                access: BTreeMap::new(),
                locked: BTreeSet::new(),
                enumerable: BTreeSet::new(),
            },
        );
        Ok(obj)
    }
    fn store_data(&mut self, st: &mut State, r: &Term, key: &str, v: &str) {
        self.update(st, r, &format!("(store {} {key} {v})", st.cells(r)), &st.size(r));
    }
    fn change_shape(&self, st: &State, obj: &Term) -> Result<()> {
        if self.trap_rank.is_some() {
            return Err(
                "descriptor changes during trap induction need a stable dispatch table".into()
            );
        }
        shape(st, obj)?;
        Ok(())
    }
    // Resolve only actual, unshadowed source functions. An opaque input
    // with the same spelling must never inherit this implementation.
    fn source_callback(&mut self, st: &State, n: P<Node>) -> Result<Option<usize>> {
        let Ok(name) = ident(n) else { return Ok(None) };
        if st.env.contains_key(&name) {
            return Ok(None);
        }
        let local = self.file.statements.nodes().iter().find(|f| {
            f.kind() == Kind::FunctionDeclaration
                && f.body().is_some()
                && f.name().is_some_and(|x| ident(x).as_ref() == Ok(&name))
        });
        let (file, node) = if let Some(&node) = local {
            (self.file, node)
        } else if self.file == self.root_file
            && let Some(&linked) = self.imports.get(&name)
        {
            linked
        } else {
            return Ok(None);
        };
        if super::is_async_function(node)
            || node.as_function_declaration().asterisk_token().is_some()
            || !super::annotations_for_node(file, node)
                .iter()
                .any(|a| a.kind == super::AnnotationKind::Collections)
        {
            return Err("expected synchronous @collections callback source".into());
        }
        if let Some(id) = self.methods.iter().position(|m| m.node == node) {
            return Ok(Some(id));
        }
        let addr = self.arbitrary("Int");
        if crate::smt::recording() {
            // An existing declaration may already occur in the input graph.
            let key = super::super::source_hash(&name);
            let _ = writeln!(self.script, ";@couple {addr} declaration {key}\n;@fresh");
        }
        self.assume(&format!("(= (kind {addr}) 6)"));
        let value = Term(Ty::Callable, format!("(obj {addr})"));
        let others = self
            .methods
            .iter()
            .filter(|m| m.value.0 == Ty::Callable)
            .map(|m| m.value.1.clone())
            .collect::<Vec<_>>();
        for other in others {
            self.assume(&format!("(distinct {} {other})", value.1));
        }
        if crate::smt::recording() {
            self.script.push_str(";@endFresh\n");
        }
        self.methods.push(Method { file, node, captures: BTreeMap::new(), value });
        Ok(Some(self.methods.len() - 1))
    }
    pub(super) fn dynamic_literal(&mut self, st: &mut State, n: P<Node>) -> Result<Term> {
        let obj = self.create_local(st, intrinsic())?;
        for &p in n.as_object_literal_expression().properties().nodes() {
            let name = p.name().ok_or("expected a named local property")?;
            if ident(name).as_deref() == Ok("__proto__") && p.kind() == Kind::PropertyAssignment {
                let parent = self.expr(st, p.as_property_assignment().initializer())?;
                if !valid_parent(&parent) {
                    return Err("unsupported literal prototype".into());
                }
                st.shapes.get_mut(&obj.1).unwrap().parent = parent;
                continue;
            }
            let key = field(name)?;
            let prop = match p.kind() {
                Kind::PropertyAssignment => p.as_property_assignment().initializer(),
                Kind::ShorthandPropertyAssignment => name,
                Kind::GetAccessor | Kind::SetAccessor => {
                    let id = self.method(st, p)?;
                    let s = st.shapes.get_mut(&obj.1).unwrap();
                    s.methods.remove(&key);
                    s.enumerable.insert(key.clone());
                    let entry = s.access.entry(key.clone()).or_default();
                    if p.kind() == Kind::GetAccessor {
                        entry.0 = Some(id);
                    } else {
                        entry.1 = Some(id);
                    }
                    self.store_data(st, &obj, &key, "hole");
                    continue;
                }
                Kind::MethodDeclaration => p,
                _ => return Err("unsupported dynamic property".into()),
            };
            let s = st.shapes.get_mut(&obj.1).unwrap();
            s.enumerable.insert(key.clone());
            s.access.remove(&key);
            s.methods.remove(&key);
            let id = if matches!(
                prop.kind(),
                Kind::MethodDeclaration | Kind::ArrowFunction | Kind::FunctionExpression
            ) {
                Some(self.method(st, prop)?)
            } else if let Some(id) = self.generated_method(st, prop)? {
                Some(id)
            } else {
                self.source_callback(st, prop)?
            };
            let value = if let Some(id) = id {
                self.methods[id].value.clone()
            } else {
                self.expr(st, prop)?
            };
            if value.0 == Ty::Callable
                && let Some(id) = self.replacement(&value)
            {
                st.shapes.get_mut(&obj.1).unwrap().methods.insert(key.clone(), id);
            }
            self.store_data(st, &obj, &key, &value.js()?);
        }
        Ok(obj)
    }
    // Number direct assignments in source order, excluding nested functions.
    // Two sites for the same key can have different normal/throw contracts.
    pub(super) fn fresh_sites(&mut self, st: &State, trap: P<Node>) -> Result<Vec<Fresh>> {
        // Discover temporary replacements too. Only a function that escapes
        // through a postcondition needs an explicit freshTrap clause.
        fn collect(
            n: P<Node>,
            visible: &mut BTreeSet<String>,
            sites: &mut Vec<(String, P<Node>, BTreeSet<String>)>,
        ) {
            match n.kind() {
                Kind::ArrowFunction
                | Kind::FunctionExpression
                | Kind::FunctionDeclaration
                | Kind::MethodDeclaration
                | Kind::GetAccessor
                | Kind::SetAccessor => return,
                Kind::Block => {
                    let mut block = visible.clone();
                    for &stmt in n.as_block().statements().nodes() {
                        collect(stmt, &mut block, sites);
                    }
                    return;
                }
                Kind::VariableDeclaration => {
                    if let Ok(name) = ident(n.as_variable_declaration().name()) {
                        visible.insert(name);
                    }
                }
                Kind::BinaryExpression => {
                    let b = n.as_binary_expression();
                    if b.operator_token().kind() == Kind::EqualsToken
                        && (matches!(
                            b.right().kind(),
                            Kind::ArrowFunction | Kind::FunctionExpression
                        ) || super::generated::constructor(b.right()).is_some())
                    {
                        let lhs = b.left();
                        let key = match lhs.kind() {
                            Kind::PropertyAccessExpression
                                if lhs.as_property_access_expression().expression().kind()
                                    == Kind::ThisKeyword =>
                            {
                                field(lhs.as_property_access_expression().name()).ok()
                            }
                            Kind::ElementAccessExpression
                                if lhs.as_element_access_expression().expression().kind()
                                    == Kind::ThisKeyword =>
                            {
                                super::string_literal_value(
                                    lhs.as_element_access_expression().argument_expression(),
                                )
                                .map(|k| text_key(&k))
                            }
                            _ => None,
                        };
                        if let Some(key) = key {
                            let node = b.right();
                            let locals = if super::generated::constructor(node).is_some() {
                                BTreeSet::new()
                            } else {
                                visible
                                    .iter()
                                    .filter(|name| {
                                        super::mentions(node, name)
                                            && !node.parameters().iter().any(|p| {
                                                ident(p.as_parameter_declaration().name()).as_ref()
                                                    == Ok(name)
                                            })
                                    })
                                    .cloned()
                                    .collect()
                            };
                            sites.push((key, node, locals));
                        }
                    }
                }
                _ => {}
            }
            n.for_each_child(&mut |c| {
                collect(c, visible, sites);
                false
            });
        }
        let mut captures = st.env.clone();
        let mut visible = BTreeSet::new();
        for p in trap.parameters().iter().skip(1) {
            let name = ident(p.as_parameter_declaration().name())?;
            captures.remove(&name);
            visible.insert(name);
        }
        let mut sites = Vec::new();
        collect(trap.body().ok_or("missing trap body")?, &mut visible, &mut sites);
        if sites.is_empty() {
            return Ok(Vec::new());
        }
        let handler = st.env.get("this").ok_or("missing handler")?.clone();
        captures.retain(|name, v| self.capturable(name, v));
        sites
            .into_iter()
            .map(|(key, node, locals)| {
                let (node, file, captures) = if let Some(body) = self.generated_body(st, node)? {
                    (body.node, body.file, body.captures)
                } else {
                    (node, self.file, captures.clone())
                };
                Ok(Fresh {
                    file,
                    chain: shape(st, &handler)?
                        .methods
                        .get(&key)
                        .and_then(|&id| self.chain_site(trap, node, &locals, id, &handler)),
                    start: self.methods.len(),
                    locals,
                    handler: handler.clone(),
                    key,
                    node,
                    captures,
                })
            })
            .collect::<Result<Vec<_>>>()
    }
    fn fresh_key(
        &mut self,
        st: &State,
        args: &[P<Node>],
    ) -> Result<(String, Option<usize>, usize)> {
        let [obj, k, rest @ ..] = args else {
            return Err("expected freshTrap(this, name[, site[, group]])".into());
        };
        if obj.kind() != Kind::ThisKeyword || k.kind() != Kind::StringLiteral {
            return Err("expected freshTrap(this, name[, site[, group]])".into());
        }
        let (rest, group) = match rest {
            [_, g] if g.kind() == Kind::NumericLiteral => (
                &rest[..1],
                g.as_numeric_literal()
                    .text()
                    .parse::<usize>()
                    .map_err(|_| "expected frame group")?,
            ),
            _ => (rest, 0),
        };
        let index = match rest {
            [] => None,
            [i] if i.kind() == Kind::NumericLiteral => Some(
                i.as_numeric_literal()
                    .text()
                    .parse::<usize>()
                    .ok()
                    .and_then(|n| n.checked_sub(1))
                    .ok_or("site numbers start at one")?,
            ),
            _ => return Err("expected a positive trap site number".into()),
        };
        Ok((self.property_key(st, *k)?.1, index, group))
    }
    fn selected_site(&self, (key, index, _): (String, Option<usize>, usize)) -> Result<&Fresh> {
        let mut sites = self.fresh.last().into_iter().flatten().filter(|f| f.key == key);
        let site = sites.nth(index.unwrap_or(0)).ok_or("missing fresh trap site")?;
        if index.is_none() && sites.next().is_some() {
            return Err("ambiguous fresh trap site, specify a site number".into());
        }
        Ok(site)
    }
    fn matches_site(&self, site: &Fresh, id: usize) -> bool {
        let m = &self.methods[id];
        self.chains.get(&id) == site.chain.as_ref().map(|(_, chain)| chain)
            && m.node == site.node
            && m.captures.len() == site.captures.len() + site.locals.len()
            && site.captures.iter().all(|(name, v)| m.captures.get(name) == Some(v))
            && site
                .locals
                .iter()
                .all(|name| m.captures.get(name).is_some_and(|v| v.0 == Ty::Binding))
    }
    pub(super) fn fresh_trap(&mut self, st: &State, args: &[P<Node>]) -> Result<Term> {
        let slot = self.fresh_key(st, args)?;
        let f = self.selected_site(slot)?;
        let k = &f.key;
        let ok = st.env.get("this") == Some(&f.handler)
            && shape(st, &f.handler)?
                .methods
                .get(k)
                .is_some_and(|&id| id >= f.start && self.matches_site(f, id));
        Ok(Term(Ty::Bool, ok.to_string()))
    }
    fn fresh_slot(&self, obj: &str, k: &str, id: usize) -> bool {
        self.fresh
            .iter()
            .flatten()
            .any(|f| f.handler.1 == obj && f.key == k && self.matches_site(f, id))
    }
    pub(super) fn trap_capture(&self, st: &State, h: &Term, k: &str, name: &str) -> Result<Term> {
        let id = shape(st, h)?.methods.get(k).ok_or("missing captured trap")?;
        let location = self.methods[*id].captures.get(name).ok_or("unknown trap capture")?;
        if location.0 != Ty::Binding {
            return Err("expected captured lexical location".into());
        }
        st.lexical.get(&location.1).cloned().ok_or_else(|| "lost lexical location".into())
    }
    // Compare environments up to a bijection of escaped lexical locations.
    // The maps span *all* slots, including unchanged methods. Sharing and
    // separation must both survive an induction step.
    pub(super) fn same_layout(
        &self,
        expected: &BTreeMap<String, Shape>,
        actual: &BTreeMap<String, Shape>,
        bound: usize,
    ) -> bool {
        let mut forward = BTreeMap::new();
        let mut reverse = BTreeMap::new();
        for (obj, s) in expected {
            let Some(other) = actual.get(obj) else {
                return false;
            };
            let mut normalized = other.clone();
            for (key, id) in &mut normalized.methods {
                let Some(&wanted) = s.methods.get(key) else {
                    return false;
                };
                if wanted != *id
                    && (wanted < bound
                        || *id < bound
                        || !self.fresh_slot(obj, key, wanted)
                        || !self.fresh_slot(obj, key, *id))
                {
                    return false;
                }
                if self.chains.get(&wanted) != self.chains.get(id) {
                    return false;
                }
                let a = &self.methods[wanted];
                let b = &self.methods[*id];
                if a.node != b.node || a.captures.len() != b.captures.len() {
                    return false;
                }
                for (name, x) in &a.captures {
                    let Some(y) = b.captures.get(name) else {
                        return false;
                    };
                    if x.0 == Ty::Binding && y.0 == Ty::Binding {
                        if forward.insert(&x.1, &y.1).is_some_and(|prev| prev != &y.1)
                            || reverse.insert(&y.1, &x.1).is_some_and(|prev| prev != &x.1)
                        {
                            return false;
                        }
                    } else if x != y {
                        return false;
                    }
                }
                *id = wanted;
            }
            if &normalized != s {
                return false;
            }
        }
        true
    }
    pub(super) fn stable_layout(&self, st: &State) -> bool {
        self.trap_layouts.first().is_none_or(|(_, _, root)| {
            root.keys().eq(st.shapes.keys())
                && st.shapes.iter().all(|(obj, s)| {
                    s.methods
                        .iter()
                        .all(|(key, &id)| id < self.method_bound || self.fresh_slot(obj, key, id))
                })
        })
    }
    pub(super) fn replacement(&self, v: &Term) -> Option<usize> {
        self.methods.iter().position(|m| m.value.1 == v.1)
    }
    fn trap_effect(
        &mut self,
        st: &State,
        args: &[P<Node>],
    ) -> Result<(Term, String, Option<usize>)> {
        let [obj, key, value] = args else {
            return Err("expected trapIs(handler, name, method)".into());
        };
        let h = self.expr(st, *obj)?;
        if key.kind() != Kind::StringLiteral
            || !matches!(value.kind(), Kind::Identifier | Kind::PropertyAccessExpression)
        {
            return Err("expected static trap name and stable method".into());
        }
        let k = self.property_key(st, *key)?.1;
        let s = shape(st, &h)?;
        if s.access.contains_key(&k) || !(s.parent.0 == Ty::Intrinsic || s.parent.1 == "nil") {
            return Err("expected a direct handler method".into());
        }
        let v = self.expr(st, *value)?;
        let id = if v.1 == "undef" {
            None
        } else {
            Some(self.replacement(&v).ok_or("expected a known handler function")?)
        };
        Ok((h, k, id))
    }
    pub(super) fn trap_is(&mut self, st: &State, args: &[P<Node>]) -> Result<Term> {
        let (h, k, id) = self.trap_effect(st, args)?;
        let same = shape(st, &h)?.methods.get(&k).copied() == id;
        let check = if same && id.is_none() {
            format!("(= (select {} {k}) hole)", st.cells(&h))
        } else {
            same.to_string()
        };
        Ok(Term(Ty::Bool, check))
    }
    pub(super) fn summary_methods(
        &mut self,
        st: &mut State,
        anns: &[super::Annotation],
        kind: super::AnnotationKind,
    ) -> Result<()> {
        let entry = st.clone();
        let mut seen = BTreeSet::new();
        let mut locations = BTreeMap::<(usize, String), Term>::new();
        for ann in anns.iter().filter(|a| a.kind == kind) {
            let root = super::formula(&ann.text)?;
            if root.kind() != Kind::CallExpression {
                continue;
            }
            let c = root.as_call_expression();
            if ident(c.expression()).as_deref() == Ok("freshTrap") {
                let slot = self.fresh_key(st, c.arguments().nodes())?;
                let group = slot.2;
                let f = self.selected_site(slot)?;
                let key = f.key.clone();
                let h = f.handler.clone();
                if st.env.get("this") != Some(&h) || !seen.insert((h.1.clone(), key.clone())) {
                    return Err("invalid fresh effect".into());
                }
                let node = f.node;
                let file = f.file;
                let chain = f.chain.clone();
                let mut captures = f.captures.clone();
                let locals = f.locals.clone();
                for name in locals {
                    let location = locations.entry((group, name.clone())).or_insert_with(|| {
                        let id = self.fresh();
                        let cell = self.arbitrary("V");
                        self.assume(&format!("(data {cell})"));
                        st.lexical.insert(id.clone(), Term(Ty::Js, cell));
                        Term(Ty::Binding, id)
                    });
                    captures.insert(name, location.clone());
                }
                // A trap may return or throw the newly installed function.
                let mut before = st.clone();
                before.env.remove("result");
                before.env.remove("exception");
                let value =
                    self.allocate(&mut before, Ty::Callable, "((as const Cells) hole)", "0");
                let s = st.shapes.get_mut(&h.1).ok_or("missing handler")?;
                s.enumerable.insert(key.clone());
                s.methods.insert(key.clone(), self.methods.len());
                self.store_data(st, &h, &key, &value.1);
                if let Some((_, chain)) = chain {
                    self.chains.insert(self.methods.len(), chain);
                }
                self.methods.push(Method { file, node, captures, value });
                continue;
            }
            if ident(c.expression()).as_deref() != Ok("trapIs") {
                continue;
            }
            let (h, key, id) = self.trap_effect(&entry, c.arguments().nodes())?;
            if !seen.insert((h.1.clone(), key.clone())) {
                return Err("duplicate trap effect".into());
            }
            let s = st.shapes.get_mut(&h.1).unwrap();
            if let Some(i) = id {
                s.enumerable.insert(key.clone());
                s.methods.insert(key, i);
            } else {
                s.enumerable.remove(&key);
                s.methods.remove(&key);
            }
        }
        Ok(())
    }
    pub(super) fn check_methods(
        &mut self,
        entry: &State,
        exits: &[(State, Term)],
        anns: &[super::Annotation],
        kind: super::AnnotationKind,
    ) -> Result<()> {
        let mut expected = entry.clone();
        self.summary_methods(&mut expected, anns, kind)?;
        for (exit, _) in exits {
            if !self.same_layout(
                &expected.shapes,
                &exit.shapes,
                self.fresh.last().and_then(|sites| sites.first()).map_or(usize::MAX, |f| f.start),
            ) {
                self.check(exit, "false");
            }
        }
        Ok(())
    }
    pub(super) fn method_value(&self, st: &State, h: &Term, k: &str) -> Result<Term> {
        let i = shape(st, h)?.methods.get(k).ok_or("expected a stable handler method")?;
        Ok(self.methods[*i].value.clone())
    }
    pub(super) fn handler_field(
        &mut self,
        st: &State,
        h: &Term,
        k: &str,
        present: bool,
    ) -> Result<Term> {
        if st.binder_depth != 0 {
            return Err("bind handler keys outside quantifiers".into());
        }
        let slot = if h.0 == Ty::External {
            self.external_cell(st, h, k, true)?
        } else {
            let s = shape(st, h)?;
            for fixed in s.access.keys().chain(s.methods.keys()) {
                self.check(st, &format!("(distinct {k} {fixed})"));
            }
            format!("(select {} {k})", st.cells(h))
        };
        Ok(if present {
            Term(Ty::Bool, format!("(distinct {slot} hole)"))
        } else {
            Term(Ty::Js, format!("(readCell {slot})"))
        })
    }
    pub(super) fn handler_method(
        &mut self,
        st: &mut State,
        h: &Term,
        op: &str,
    ) -> Result<Option<usize>> {
        let key = text_key(op);
        if h.0 == Ty::External {
            let cell = self.external_cell(st, h, &key, false)?;
            self.check(st, &format!("(not ((_ is obj) {cell}))"));
            self.type_guard(st, &format!("(or (= {cell} hole) (= {cell} undef) (= {cell} nil))"));
            return Ok(None);
        }
        let mut cur = h.clone();
        while cur.0 == Ty::Dynamic {
            let s = shape(st, &cur)?.clone();
            if let Some(&(getter, _)) = s.access.get(&key) {
                let Some(i) = getter else {
                    return Ok(None);
                };
                // An external getter may itself return arbitrary trap code.
                // Dispatch will abstract both calls as one internal operation.
                if self.methods[i].value.0 == Ty::ForeignAccessor
                    || self.opaque_functions.contains(&self.methods[i].node)
                {
                    return Ok(Some(i));
                }
                let value = self.accessor(st, h, i, None)?;
                if let Some(id) = self.methods.iter().position(|m| m.value.1 == value.1) {
                    return Ok(Some(id));
                }
                let v = value.js()?;
                self.check(st, &format!("(or (= {v} undef) (= {v} nil))"));
                return Ok(None);
            }
            if let Some(id) = s.methods.get(&key) {
                return Ok(Some(*id));
            }
            let slot = format!("(select {} {key})", st.cells(&cur));
            self.check(st, &format!("(not ((_ is obj) {slot}))"));
            if s.parent.0 == Ty::Dynamic {
                self.check(st, &format!("(= {slot} hole)"));
            } else {
                self.type_guard(
                    st,
                    &format!("(or (= {slot} hole) (= {slot} undef) (= {slot} nil))"),
                );
            }
            cur = s.parent;
        }
        if cur.0 != Ty::Intrinsic && cur.1 != "nil" {
            return Err("unknown inherited handler".into());
        }
        Ok(None)
    }
    fn accessor(
        &mut self,
        st: &mut State,
        receiver: &Term,
        id: usize,
        arg: Option<&Term>,
    ) -> Result<Term> {
        let method = &self.methods[id];
        if self.opaque_functions.contains(&method.node) {
            return self.opaque_effect(st, None, "apply");
        }
        if method.value.0 == Ty::ForeignAccessor {
            let source = method.value.clone();
            return self.opaque_effect(
                st,
                Some(&source),
                if arg.is_some() { "set" } else { "get" },
            );
        }
        let node = method.node;
        if self.active_traps.iter().any(|(_, t)| *t == node) {
            self.check(st, "false");
            st.path = "false".into();
            return Ok(missing());
        }
        let mut local = st.clone();
        local.env.clone_from(&method.captures);
        if node.kind() != Kind::ArrowFunction {
            local.env.insert("this".into(), receiver.clone());
        }
        for (i, p) in node.parameters().iter().enumerate() {
            let param = p.as_parameter_declaration();
            if param.initializer().is_some() || param.dot_dot_dot_token().is_some() || i > 0 {
                return Err("unsupported accessor parameters".into());
            }
            let name = ident(param.name())?;
            check_binding(&name)?;
            local.env.insert(name, arg.cloned().unwrap_or_else(missing));
        }
        let outer_file = std::mem::replace(&mut self.file, method.file);
        let anns = super::annotations_for_node(self.file, node);
        let result = self.run_callback(st, local, receiver, node, &anns);
        self.file = outer_file;
        result
    }
    fn set_parent(&self, st: &mut State, obj: &Term, parent: &Term) -> Result<Term> {
        self.change_shape(st, obj)?;
        if !valid_parent(parent) {
            return Err("unknown prototype identity".into());
        }
        let mut cur = parent.clone();
        let mut seen = BTreeSet::new();
        while cur.0 == Ty::Dynamic {
            if cur.1 == obj.1 || !seen.insert(cur.1.clone()) {
                return Ok(Term(Ty::Bool, "false".into()));
            }
            cur = shape(st, &cur)?.parent.clone();
        }
        st.shapes.get_mut(&obj.1).unwrap().parent = parent.clone();
        Ok(yes())
    }
    // OrdinarySetWithOwnDescriptor writes to the original receiver, not
    // necessarily the object that supplied the inherited property.
    pub(super) fn own_write(
        &mut self,
        st: &mut State,
        receiver: &Term,
        k: &str,
        v: &Term,
    ) -> Result<Term> {
        let r = if receiver.0 == Ty::Proxy {
            let proxy = self.proxies.get(&receiver.1).cloned().ok_or("missing receiver")?;
            if let Some(h) = &proxy.handler {
                for op in ["defineProperty", "getOwnPropertyDescriptor"] {
                    if self.handler_method(st, h, op)?.is_some() {
                        return Err("custom receiver descriptors".into());
                    }
                }
            }
            if !proxy.ordinary_receiver() {
                return Err("custom receiver descriptors".into());
            }
            let target = proxy.target.clone();
            let revoked = self.revoked(st, receiver)?;
            if revoked.1 != "false" {
                self.type_guard(st, &format!("(not {})", revoked.1));
            }
            target
        } else {
            receiver.clone()
        };
        if r.0 == Ty::Dynamic {
            let s = shape(st, &r)?;
            if !k.starts_with("(txt ") {
                for key in s.methods.keys().chain(s.access.keys()) {
                    self.check(st, &format!("(distinct {k} {key})"));
                }
            }
            if s.access.contains_key(k) {
                return Ok(Term(Ty::Bool, "false".into()));
            }
            if s.methods.contains_key(k) {
                st.shapes.get_mut(&r.1).unwrap().methods.remove(k);
            }
        } else if r.0 == Ty::External {
            self.check(
                st,
                &format!("(and (protoNode {}) (distinct {} (obj objectProto)))", r.1, r.1),
            );
        } else if r.0 != Ty::Record {
            return Err("unsupported write receiver".into());
        }
        self.store_data(st, &r, k, &v.js()?);
        Ok(yes())
    }
    pub(super) fn object_op(
        &mut self,
        st: &mut State,
        target: &Term,
        op: &str,
        args: &[Term],
    ) -> Result<Term> {
        self.spend()?;
        if target.0 == Ty::Opaque {
            return self.opaque_effect(st, Some(target), op);
        }
        if target.0 == Ty::External {
            return self.external_op(st, target, op, args);
        }
        self.lookup(st, target, op, args)
    }
    fn access_value(
        &mut self,
        st: &mut State,
        receiver: &Term,
        op: &str,
        args: &[Term],
        pair: (Option<usize>, Option<usize>),
    ) -> Result<Term> {
        match (op, pair) {
            ("has", _) => Ok(yes()),
            ("get", (Some(i), _)) => self.accessor(st, receiver, i, None),
            ("get", _) => Ok(missing()),
            ("set", (_, Some(i))) => {
                self.accessor(st, receiver, i, Some(&args[1]))?;
                Ok(yes())
            }
            _ => Ok(Term(Ty::Bool, "false".into())),
        }
    }
    fn lookup(&mut self, st: &mut State, target: &Term, op: &str, args: &[Term]) -> Result<Term> {
        match op {
            "getPrototypeOf" => return Ok(shape(st, target)?.parent.clone()),
            "getOwnPropertyDescriptor" => return self.accessor_descriptor(st, target, &args[0]),
            "setPrototypeOf" => return self.set_parent(st, target, &args[0]),
            "get" | "set" | "has" | "deleteProperty" => {}
            _ => return Err(format!("unsupported ordinary operation {op}")),
        }
        let k = &args[0].1;
        let receiver = match op {
            "get" => args.get(1),
            "set" => args.get(2),
            _ => None,
        }
        .unwrap_or(target);
        let mut cur = target.clone();
        let mut visited = BTreeSet::new();
        let mut forwarded_guards = Vec::new();
        let mut pending = st.clone();
        let mut exits = Vec::new();
        loop {
            // Ordinary and transparent exotic links share one iterative
            // walk. A cycle without an intervening effect cannot terminate.
            if !visited.insert(cur.1.clone()) {
                self.check(&pending, "false");
                break;
            }
            if cur.0 == Ty::Proxy {
                if let Some((next, explicit)) = self.transparent_target(&mut pending, &cur, op)? {
                    if explicit {
                        forwarded_guards.push((pending.path.clone(), next.clone()));
                    }
                    cur = next;
                    continue;
                }
                let mut forwarded = args.to_vec();
                if (op == "get" && args.len() == 1) || (op == "set" && args.len() == 2) {
                    forwarded.push(receiver.clone());
                }
                let value = self.dispatch(&mut pending, &cur, op, forwarded)?;
                exits.push((pending, value));
                break;
            }
            if cur.0 == Ty::External && op != "set" {
                let mut live = pending.clone();
                live.path = self
                    .define("Bool", &format!("(and {} (distinct {} nil))", pending.path, cur.1));
                let cell = self.external_cell(&live, &cur, k, false)?;
                let inherited = format!("(ite (= {} nil) hole {cell})", cur.1);
                let out = if op == "has" {
                    Term(Ty::Bool, format!("(distinct {inherited} hole)"))
                } else {
                    Term(Ty::Js, format!("(readCell {inherited})"))
                };
                exits.push((pending, out));
                break;
            }
            if cur.1 == "nil" || matches!(cur.0, Ty::Intrinsic | Ty::External) {
                let value = match op {
                    "set" => self.own_write(&mut pending, receiver, k, &args[1])?,
                    "has" => Term(Ty::Bool, "false".into()),
                    _ => missing(),
                };
                exits.push((pending, value));
                break;
            }
            let mut next = intrinsic();
            if cur.0 == Ty::Dynamic {
                let s = shape(&pending, &cur)?.clone();
                if !k.starts_with("(txt ") {
                    // Evaluate a getter or setter only on the matching
                    // path. Other paths continue up the prototype chain.
                    for (key, &pair) in &s.access {
                        if op == "deleteProperty" {
                            self.check(&pending, &format!("(distinct {k} {key})"));
                            continue;
                        }
                        let mut selected = pending.clone();
                        selected.path =
                            self.define("Bool", &format!("(and {} (= {k} {key}))", pending.path));
                        let value = self.access_value(&mut selected, receiver, op, args, pair)?;
                        exits.push((selected, value));
                        pending.path = self.define(
                            "Bool",
                            &format!("(and {} (distinct {k} {key}))", pending.path),
                        );
                    }
                    if matches!(op, "set" | "deleteProperty") {
                        for key in s.methods.keys() {
                            self.check(&pending, &format!("(distinct {k} {key})"));
                        }
                    }
                }
                if op == "deleteProperty" {
                    if s.locked.contains(k) {
                        return Ok(Term(Ty::Bool, "false".into()));
                    }
                    if s.methods.contains_key(k) || s.access.contains_key(k) {
                        if s.access.contains_key(k) {
                            self.change_shape(st, target)?;
                        }
                        let d = st.shapes.get_mut(&cur.1).unwrap();
                        d.access.remove(k);
                        d.methods.remove(k);
                        d.enumerable.remove(k);
                    }
                    self.store_data(st, &cur, k, "hole");
                    return Ok(yes());
                }
                if let Some(&pair) = s.access.get(k) {
                    let v = self.access_value(&mut pending, receiver, op, args, pair)?;
                    exits.push((pending, v));
                    break;
                }
                next = s.parent;
            }
            let cell = format!("(select {} {k})", pending.cells(&cur));
            let mut found = pending.clone();
            found.path =
                self.define("Bool", &format!("(and {} (distinct {cell} hole))", pending.path));
            let v = match op {
                "get" => Term(Ty::Js, cell.clone()),
                "has" => yes(),
                "set" => self.own_write(&mut found, receiver, k, &args[1])?,
                _ => return Err("unexpected descriptor operation".into()),
            };
            exits.push((found, v));
            pending.path = self.define("Bool", &format!("(and {} (= {cell} hole))", pending.path));
            cur = next;
        }
        let out = self.join(st, exits)?;
        // Transparent traps still check the target after a deeper getter
        // or setter has executed. Unwind those checks in reverse order.
        for (path, obj) in forwarded_guards.into_iter().rev() {
            for (key, read, write) in Self::fixed_accessors(st, &obj)? {
                let ok = match op {
                    "get" if !read => format!("(= {} undef)", out.js()?),
                    "set" if !write => format!("(= {} (bit false))", out.js()?),
                    "has" => format!("(= {} (bit true))", out.js()?),
                    _ => continue,
                };
                self.type_guard(st, &format!("(=> (and {path} (= {k} {key})) {ok})"));
            }
        }
        Ok(out)
    }
    pub(super) fn fixed_accessors(st: &State, obj: &Term) -> Result<Vec<(String, bool, bool)>> {
        if obj.0 != Ty::Dynamic {
            return Ok(Vec::new());
        }
        let s = shape(st, obj)?;
        Ok(s.locked
            .iter()
            .map(|k| {
                let (g, w) = s.access[k];
                (k.clone(), g.is_some(), w.is_some())
            })
            .collect())
    }
    pub(super) fn validate_fixed_descriptor(
        &mut self,
        st: &mut State,
        target: &Term,
        key: &Term,
        result: &Term,
    ) -> Result<Term> {
        let value = result.js()?;
        self.type_guard(st, &format!("((_ is obj) {value})"));
        self.check(st, &format!("(= (kind (addr {value})) 4)"));
        let cells = st.cells(&Term(Ty::Record, value));
        let copy = self.accessor_descriptor(st, target, key)?;
        let expected = st.cells(&copy);
        self.type_guard(
            st,
            &format!(
                "(or (distinct (select {cells} {}) hole) (distinct (select {cells} {}) hole))",
                text_key("get"),
                text_key("set")
            ),
        );
        for name in ["value", "writable"] {
            self.type_guard(st, &format!("(= (select {cells} {}) hole)", text_key(name)));
        }
        for name in ["get", "set", "enumerable", "configurable"] {
            let k = text_key(name);
            let v = format!("(select {cells} {k})");
            let completed = if matches!(name, "get" | "set") {
                format!("(readCell {v})")
            } else {
                self.check(st, &format!("(or (= {v} hole) ((_ is bit) {v}))"));
                format!("(ite (= {v} hole) (bit false) {v})")
            };
            self.type_guard(st, &format!("(= {completed} (select {expected} {k}))"));
        }
        self.assume(&format!("(distinct {} {})", copy.1, result.js()?));
        Ok(copy)
    }
    fn accessor_descriptor(&mut self, st: &mut State, obj: &Term, key: &Term) -> Result<Term> {
        let s = shape(st, obj)?;
        let (g, w) = s.access.get(&key.1).ok_or("expected a known accessor")?;
        let mut cells = "((as const Cells) hole)".to_owned();
        for (name, value) in [
            ("get", g.map_or_else(missing, |i| self.methods[i].value.clone())),
            ("set", w.map_or_else(missing, |i| self.methods[i].value.clone())),
            ("enumerable", Term(Ty::Bool, s.enumerable.contains(&key.1).to_string())),
            ("configurable", Term(Ty::Bool, (!s.locked.contains(&key.1)).to_string())),
        ] {
            cells = format!("(store {cells} {} {})", text_key(name), value.js()?);
        }
        Ok(self.allocate(st, Ty::Record, &cells, "0"))
    }
    fn define_access(
        &mut self,
        st: &mut State,
        obj: &Term,
        key: &Term,
        desc: P<Node>,
    ) -> Result<bool> {
        if desc.kind() != Kind::ObjectLiteralExpression || !key.1.starts_with("(txt ") {
            return Err("expected static accessor descriptor".into());
        }
        self.change_shape(st, obj)?;
        let mut configurable = None;
        let mut enumerable = None;
        let mut getter = None;
        let mut setter = None;
        for &prop in desc.as_object_literal_expression().properties().nodes() {
            let name = ident(prop.name().ok_or("missing descriptor key")?)?;
            let value = match prop.kind() {
                Kind::MethodDeclaration => prop,
                Kind::PropertyAssignment => prop.as_property_assignment().initializer(),
                _ => return Err("unsupported descriptor member".into()),
            };
            match name.as_str() {
                "get" | "set" => {
                    let id = if ident(value).as_deref() == Ok("undefined") {
                        None
                    } else if let Some(id) = self.source_callback(st, value)? {
                        Some(id)
                    } else if matches!(
                        value.kind(),
                        Kind::Identifier | Kind::PropertyAccessExpression
                    ) {
                        let method = self.effect(st, value)?;
                        if method.0 == Ty::ForeignAccessor && self.replacement(&method).is_none() {
                            self.methods.push(Method {
                                file: self.file,
                                node: value,
                                captures: BTreeMap::new(),
                                value: method.clone(),
                            });
                        }
                        Some(
                            self.replacement(&method)
                                .ok_or("expected a known accessor identity")?,
                        )
                    } else {
                        Some(self.method(st, value)?)
                    };
                    if name == "get" {
                        getter = Some(id);
                    } else {
                        setter = Some(id);
                    }
                }
                "enumerable" | "configurable"
                    if matches!(value.kind(), Kind::TrueKeyword | Kind::FalseKeyword) =>
                {
                    let flag = Some(value.kind() == Kind::TrueKeyword);
                    if name == "configurable" {
                        configurable = flag;
                    } else {
                        enumerable = flag;
                    }
                }
                _ => return Err("expected an accessor descriptor with literal flags".into()),
            }
        }
        let s = st.shapes.get_mut(&obj.1).unwrap();
        let k = &key.1;
        let old = s.access.get(k).copied();
        if old.is_none() && getter.is_none() && setter.is_none() {
            return Err("expected an accessor descriptor".into());
        }
        let (g, w) = old.unwrap_or_default();
        let pair = (getter.unwrap_or(g), setter.unwrap_or(w));
        let was_enum = s.enumerable.contains(k);
        if s.locked.contains(k) {
            return Ok(configurable != Some(true)
                && enumerable.unwrap_or(was_enum) == was_enum
                && pair == (g, w));
        }
        // Omitted flags retain existing attributes. New properties default
        // to non-configurable and non-enumerable.
        let previous = old.is_some() || s.methods.contains_key(k) || was_enum;
        let cell = format!("(select {} {k})", st.cells(obj));
        if old.is_none() && (configurable.is_none() || enumerable.is_none()) {
            self.check(st, &format!("(= (distinct {cell} hole) {previous})"));
        }
        let s = st.shapes.get_mut(&obj.1).unwrap();
        if !configurable.unwrap_or(previous) {
            s.locked.insert(k.clone());
        }
        if enumerable.unwrap_or(was_enum || s.methods.contains_key(k)) {
            s.enumerable.insert(k.clone());
        } else {
            s.enumerable.remove(k);
        }
        s.methods.remove(k);
        s.access.insert(k.clone(), pair);
        self.store_data(st, obj, k, "hole");
        Ok(true)
    }
    pub(super) fn object_effect(&mut self, st: &mut State, n: P<Node>) -> Result<Option<Term>> {
        if matches!(n.kind(), Kind::ArrowFunction | Kind::FunctionExpression)
            && self.active_traps.last().is_some_and(|(_, t)| t.kind() == Kind::GetAccessor)
        {
            let id = self.method(st, n)?;
            return Ok(Some(self.methods[id].value.clone()));
        }
        if n.kind() == Kind::CallExpression {
            let c = n.as_call_expression();
            if c.expression().kind() == Kind::ElementAccessExpression {
                let p = c.expression().as_element_access_expression();
                if let Some(obj) = local(st, p.expression())
                    && obj.0 == Ty::Dynamic
                {
                    let key = self.property_key(st, p.argument_expression())?;
                    if let Some(&id) = shape(st, &obj)?.methods.get(&key.1) {
                        return self.invoke_method(st, id, obj, c.arguments().nodes()).map(Some);
                    }
                    if let Some(&id) = self.field_candidates.get(&(obj.1.clone(), key.1.clone())) {
                        let read = self.object_op(st, &obj, "get", &[key])?.js()?;
                        self.check(st, &format!("(= {read} {})", self.methods[id].value.1));
                        return self.invoke_method(st, id, obj, c.arguments().nodes()).map(Some);
                    }
                }
            }
            if c.expression().kind() != Kind::PropertyAccessExpression {
                return Ok(None);
            }
            let p = c.expression().as_property_access_expression();
            let Ok(base) = ident(p.expression()) else {
                return Ok(None);
            };
            let op = ident(p.name())?;
            if !matches!(base.as_str(), "Object" | "Reflect") {
                return Ok(None);
            }
            match (op.as_str(), c.arguments().nodes()) {
                ("create", [parent]) if base == "Object" => {
                    let value = self.effect(st, *parent)?;
                    return self.create_local(st, value).map(Some);
                }
                ("getOwnPropertyDescriptor", [r, k]) if local(st, *r).is_some() => {
                    let obj = local(st, *r).unwrap();
                    let key = self.property_key(st, *k)?;
                    return self.accessor_descriptor(st, &obj, &key).map(Some);
                }
                ("defineProperty", [r, k, d]) if local(st, *r).is_some() => {
                    let obj = local(st, *r).unwrap();
                    let key = self.property_key(st, *k)?;
                    let ok = self.define_access(st, &obj, &key, *d)?;
                    if base == "Object" {
                        if !ok {
                            self.type_guard(st, "false");
                        }
                        return Ok(Some(obj));
                    }
                    return Ok(Some(Term(Ty::Bool, ok.to_string())));
                }
                ("getPrototypeOf", [r]) if base == "Object" => {
                    let obj = self.expr(st, *r)?;
                    let v = if obj.0 == Ty::Proxy {
                        self.dispatch(st, &obj, &op, vec![])?
                    } else {
                        self.forward(st, &obj, &op, &[])?
                    };
                    return Ok(Some(v));
                }
                ("setPrototypeOf", [r, parent]) if base == "Object" => {
                    let obj = self.expr(st, *r)?;
                    let proto = self.effect(st, *parent)?;
                    let ok = if obj.0 == Ty::Proxy {
                        self.dispatch(st, &obj, &op, vec![proto])?
                    } else {
                        self.forward(st, &obj, &op, &[proto])?
                    };
                    self.type_guard(st, &ok.1);
                    return Ok(Some(obj));
                }
                _ => return Ok(None),
            }
        }
        let (target, op, rhs) = match n.kind() {
            Kind::DeleteExpression => {
                (n.as_delete_expression().expression(), "deleteProperty", None)
            }
            Kind::BinaryExpression => {
                let b = n.as_binary_expression();
                match b.operator_token().kind() {
                    Kind::EqualsToken => (b.left(), "set", Some(b.right())),
                    Kind::InKeyword => {
                        let Some(r) = local(st, b.right()) else {
                            return Ok(None);
                        };
                        let k = self.property_key(st, b.left())?;
                        return self.object_op(st, &r, "has", &[k]).map(Some);
                    }
                    _ => return Ok(None),
                }
            }
            Kind::PropertyAccessExpression | Kind::ElementAccessExpression => (n, "get", None),
            _ => return Ok(None),
        };
        let (obj, key) = match target.kind() {
            Kind::PropertyAccessExpression => {
                let p = target.as_property_access_expression();
                let Some(r) = local(st, p.expression()) else {
                    return Ok(None);
                };
                (r, Term(Ty::Key, field(p.name())?))
            }
            Kind::ElementAccessExpression => {
                let p = target.as_element_access_expression();
                let Some(r) = local(st, p.expression()) else {
                    return Ok(None);
                };
                (r, self.property_key(st, p.argument_expression())?)
            }
            _ => return Ok(None),
        };
        if obj.0 == Ty::Dynamic && op == "get" && shape(st, &obj)?.methods.contains_key(&key.1) {
            return self.method_value(st, &obj, &key.1).map(Some);
        }
        if let Some(rhs) = rhs {
            let existing = if let Some(id) = self.generated_method(st, rhs)? {
                Some(id)
            } else if let Some(id) = self.source_callback(st, rhs)? {
                Some(id)
            } else if rhs.kind() == Kind::Identifier {
                st.binding(&ident(rhs)?).and_then(|v| self.replacement(v))
            } else if rhs.kind() == Kind::PropertyAccessExpression {
                let p = rhs.as_property_access_expression();
                if let Some(r) = local(st, p.expression())
                    && r.0 == Ty::Dynamic
                {
                    shape(st, &r)?.methods.get(&field(p.name())?).copied()
                } else {
                    None
                }
            } else {
                None
            };
            if existing.is_some()
                || matches!(rhs.kind(), Kind::ArrowFunction | Kind::FunctionExpression)
            {
                let s = shape(st, &obj)?;
                if !key.1.starts_with("(txt ") {
                    // Auxiliary callable fields belong to the unbounded data
                    // heap. A symbolic write must preserve the trap table.
                    for name in super::proxy::TRAPS {
                        self.check(st, &format!("(distinct {} {})", key.1, text_key(name)));
                    }
                    let id = if let Some(i) = existing { i } else { self.method(st, rhs)? };
                    let value = self.methods[id].value.clone();
                    self.field_candidates.insert((obj.1.clone(), key.1.clone()), id);
                    let ok = self.object_op(st, &obj, "set", &[key, value.clone()])?;
                    self.type_guard(st, &ok.1);
                    return Ok(Some(value));
                }
                if s.access.contains_key(&key.1)
                    || s.parent.0 != Ty::Intrinsic && s.parent.1 != "nil"
                {
                    return Err("expected a named own method".into());
                }
                let id = if let Some(i) = existing { i } else { self.method(st, rhs)? };
                let s = st.shapes.get_mut(&obj.1).unwrap();
                s.enumerable.insert(key.1.clone());
                s.methods.insert(key.1.clone(), id);
                let v = self.methods[id].value.clone();
                self.store_data(st, &obj, &key.1, &v.1);
                return Ok(Some(v));
            }
            let v = self.effect(st, rhs)?;
            let result = self.object_op(st, &obj, op, &[key, v.clone()])?;
            let ok = self.boolean(st, &result)?;
            self.type_guard(st, &ok);
            return Ok(Some(v));
        }
        let candidate = self.field_candidates.get(&(obj.1.clone(), key.1.clone())).copied();
        let v = self.object_op(st, &obj, op, &[key])?;
        if op == "get"
            && v.0 == Ty::Js
            && let Some(id) = candidate
        {
            self.loaded_candidates.insert(v.1.clone(), id);
        }
        if op == "deleteProperty" {
            self.type_guard(st, &v.1);
        }
        Ok(Some(v))
    }
}
