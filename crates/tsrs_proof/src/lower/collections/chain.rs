//! Structural induction for an immutable chain of callable predecessors.
//! The base contract is proved both for the seed and for a wrapper with
//! a strictly older predecessor. No path is justified by stack exhaustion.
use super::{
    Annotation, AnnotationKind, Builder, Kind, Node, P, Result, State, Term, Ty,
    annotations_for_node, check_binding, ident,
};
use std::collections::BTreeSet;

#[derive(Clone, PartialEq, Eq)]
pub(super) struct Chain {
    base: usize,
    pub(super) cycle: Option<(Term, String)>,
    pub(super) link: String,
}
#[derive(Clone)]
struct Contract {
    names: Vec<String>,
    clauses: Vec<Annotation>,
    measure: Option<String>,
}
#[derive(Clone)]
pub(super) struct Hypothesis {
    alternatives: Vec<Contract>,
    kinds: Vec<Ty>,
    rank: Option<String>,
}
impl Contract {
    fn new(node: P<Node>, mut clauses: Vec<Annotation>) -> Result<Self> {
        let names = parameters(node)?;
        let mut measure = None;
        for a in &clauses {
            match a.kind {
                AnnotationKind::Requires
                | AnnotationKind::Ensures
                | AnnotationKind::Signals
                | AnnotationKind::Collections => {}
                AnnotationKind::Decreases if measure.is_none() => measure = Some(a.text.clone()),
                _ => return Err("unsupported closure contract".into()),
            }
        }
        clauses.retain(|a| a.kind != AnnotationKind::Decreases);
        if !clauses.iter().any(|a| a.kind == AnnotationKind::Ensures)
            || names.iter().collect::<BTreeSet<_>>().len() != names.len()
        {
            return Err("closure contract needs @ensures and distinct parameters".into());
        }
        Ok(Self { names, clauses, measure })
    }
}
pub(super) fn bare(mut n: P<Node>) -> P<Node> {
    while n.kind() == Kind::NonNullExpression {
        n = n.as_non_null_expression().expression();
    }
    n
}
fn parameters(node: P<Node>) -> Result<Vec<String>> {
    node.parameters()
        .iter()
        .map(|p| {
            let p = p.as_parameter_declaration();
            let name = ident(p.name())?;
            check_binding(&name)?;
            if p.initializer().is_some() || p.dot_dot_dot_token().is_some() {
                return Err("expected simple closure parameters".into());
            }
            Ok(name)
        })
        .collect()
}
// A pure tail forwarder evaluates no user code beyond its predecessor.
// Any number of these has exactly the effect of calling the original seed.
fn forwards(node: P<Node>, link: &str, names: &[String]) -> bool {
    let Some(mut body) = node.body() else {
        return false;
    };
    if body.kind() == Kind::Block {
        let [stmt] = body.as_block().statements().nodes() else {
            return false;
        };
        if stmt.kind() != Kind::ReturnStatement {
            return false;
        }
        let Some(value) = stmt.as_return_statement().expression() else {
            return false;
        };
        body = value;
    }
    if body.kind() != Kind::CallExpression {
        return false;
    }
    let c = body.as_call_expression();
    ident(bare(c.expression())).as_deref() == Ok(link)
        && c.arguments().nodes().len() == names.len()
        && c.arguments().nodes().iter().zip(names).all(|(&n, k)| ident(n).as_ref() == Ok(k))
}
impl Builder {
    pub(super) fn chain_site(
        &self,
        trap: P<Node>,
        node: P<Node>,
        locals: &BTreeSet<String>,
        previous: usize,
        handler: &Term,
    ) -> Option<(usize, Chain)> {
        fn calls(n: P<Node>, name: &str) -> bool {
            (n.kind() == Kind::CallExpression
                && ident(bare(n.as_call_expression().expression())).as_deref() == Ok(name))
                || n.for_each_child(&mut |c| calls(c, name))
        }
        if locals.len() != 1 {
            return None;
        }
        let link = locals.first()?;
        let body = trap.body()?;
        if super::assigned(node, link) {
            return None;
        }
        let cyclic = super::assigned(body, link);
        if node.kind() == Kind::FunctionExpression && node.name().is_some() {
            return None;
        }
        if body.kind() != Kind::Block
            || !calls(node, link)
            || !body.as_block().statements().nodes().iter().any(|stmt| {
                if stmt.kind() != Kind::VariableStatement {
                    return false;
                }
                let list = stmt.as_variable_statement().declaration_list();
                list.flags().intersects(if cyclic {
                    tsrs_ast::NodeFlags::Let
                } else {
                    tsrs_ast::NodeFlags::Const
                }) && list
                    .as_variable_declaration_list()
                    .declarations()
                    .nodes()
                    .iter()
                    .any(|d| ident(d.as_variable_declaration().name()).as_ref() == Ok(link))
            })
        {
            return None;
        }
        let base = if let Some(old) = self.chains.get(&previous) {
            if self.methods[previous].node != node || old.link != *link {
                return None;
            }
            old.base
        } else {
            previous
        };
        // The assignment is only a candidate. At invocation, prove the
        // actual captured identity for every edge before using induction.
        let cycle = if cyclic {
            let key = body.as_block().statements().nodes().iter().rev().find_map(|s| {
                if s.kind() != Kind::ExpressionStatement {
                    return None;
                }
                let n = s.as_expression_statement().expression();
                if n.kind() != Kind::BinaryExpression {
                    return None;
                }
                let b = n.as_binary_expression();
                if b.operator_token().kind() != Kind::EqualsToken
                    || ident(b.left()).as_ref() != Ok(link)
                    || b.right().kind() != Kind::PropertyAccessExpression
                {
                    return None;
                }
                let p = b.right().as_property_access_expression();
                if p.expression().kind() != Kind::ThisKeyword {
                    return None;
                }
                super::field(p.name()).ok()
            })?;
            Some((handler.clone(), key))
        } else {
            None
        };
        Some((previous, Chain { base, cycle, link: link.clone() }))
    }

    // Each edge gets its own actual arguments. Generalize the inputs in
    // both induction cases so the proof also covers transformed values.
    fn chain_bindings(
        &mut self,
        st: &mut State,
        c: &Contract,
        kinds: &[Ty],
        actual: Option<&[Term]>,
    ) -> Result<()> {
        if kinds.len() != c.names.len() || actual.is_some_and(|args| args.len() < kinds.len()) {
            return Err("closure chain arity mismatch".into());
        }
        st.env.clear();
        for (i, (name, &kind)) in c.names.iter().zip(kinds).enumerate() {
            let v = if let Some(values) = actual { values[i].js()? } else { self.arbitrary("V") };
            let domain = match kind {
                Ty::Record => format!("(and ((_ is obj) {v}) (= (kind (addr {v})) 4))"),
                Ty::Array => format!("(and ((_ is obj) {v}) (= (kind (addr {v})) 1))"),
                _ => format!("(data {v})"),
            };
            if actual.is_some() {
                self.check(st, &domain);
            }
            st.path = self.define("Bool", &format!("(and {} {domain})", st.path));
            st.env.insert(name.clone(), Term(kind, v));
        }
        let entry = std::mem::replace(&mut self.entry, st.clone());
        let spec = std::mem::replace(&mut self.spec, true);
        for a in c.clauses.iter().filter(|a| a.kind == AnnotationKind::Requires) {
            let test = self.cond(st, super::formula(&a.text)?)?;
            if actual.is_some() {
                self.check(st, &test);
            }
            st.path = self.define("Bool", &format!("(and {} {test})", st.path));
        }
        self.spec = spec;
        self.entry = entry;
        Ok(())
    }
    fn chain_summary(
        &mut self,
        st: &mut State,
        c: &Contract,
        kinds: &[Ty],
        args: &[Term],
        rank: Option<&str>,
    ) -> Result<Term> {
        let mut local = st.clone();
        self.chain_bindings(&mut local, c, kinds, Some(args))?;
        let outer = std::mem::replace(&mut self.entry, local.clone());
        self.spec = true;
        if let Some(text) = &c.measure {
            let next = self.measure(&local, text)?;
            if let Some(old) = rank {
                self.check(&local, &format!("(< {next} {old})"));
            }
        }
        self.apply_summary(st, local, &c.clauses, outer)
    }
    pub(super) fn call_saved(&mut self, st: &mut State, n: P<Node>) -> Result<Option<Term>> {
        let call = n.as_call_expression();
        let name = ident(bare(call.expression()))?;
        let Some(value) = st.binding(&name).cloned() else { return Ok(None) };
        let args = call.arguments().nodes();
        if value.0 == Ty::Predecessor {
            let h = self.induction.clone().ok_or("missing chain hypothesis")?;
            let mut values = Vec::new();
            for &arg in args {
                values.push(self.effect(st, arg)?);
            }
            if values.len() != h.kinds.len() {
                return Err("closure chain arity mismatch".into());
            }
            // A shorter chain can be the seed or another wrapper. Keep the
            // two contracts disjoint, including their exceptional outcomes.
            let choice = self.arbitrary("Bool");
            let mut exits = Vec::new();
            for (i, case) in h.alternatives.iter().enumerate() {
                let mut branch = st.clone();
                if h.alternatives.len() > 1 {
                    let guard = if i == 0 { choice.clone() } else { format!("(not {choice})") };
                    branch.path = self.define("Bool", &format!("(and {} {guard})", branch.path));
                }
                let result =
                    self.chain_summary(&mut branch, case, &h.kinds, &values, h.rank.as_deref())?;
                exits.push((branch, result));
            }
            return self.join(st, exits).map(Some);
        }
        let id = if value.0 == Ty::Callable {
            self.methods.iter().position(|m| m.value == value).ok_or("unknown saved function")?
        } else if value.0 == Ty::Js
            && let Some(&id) = self.loaded_candidates.get(&value.1)
        {
            self.check(st, &format!("(= {} {})", value.1, self.methods[id].value.1));
            id
        } else {
            return Ok(None);
        };
        self.invoke_method(st, id, Term(Ty::Js, "undef".into()), args).map(Some)
    }

    pub(super) fn invoke_method(
        &mut self,
        st: &mut State,
        id: usize,
        receiver: Term,
        args: &[P<Node>],
    ) -> Result<Term> {
        let mut values = Vec::new();
        for &arg in args {
            values.push(self.effect(st, arg)?);
        }
        if self.chains.contains_key(&id) {
            return self.execute_chain(st, id, &values);
        }
        self.invoke_body(st, id, receiver, &values)
    }
    fn invoke_body(
        &mut self,
        st: &mut State,
        id: usize,
        receiver: Term,
        values: &[Term],
    ) -> Result<Term> {
        let method = &self.methods[id];
        let node = method.node;
        if self.opaque_functions.contains(&node) {
            return self.opaque_effect(st, None, "apply");
        }
        if self.active_traps.iter().any(|(_, t)| *t == node) {
            return Err("unmeasured saved function cycle".into());
        }
        let mut local = st.clone();
        local.env.clone_from(&method.captures);
        if node.kind() != Kind::ArrowFunction {
            local.env.insert("this".into(), receiver);
        }
        for (i, key) in parameters(node)?.into_iter().enumerate() {
            local.env.insert(key, values.get(i).cloned().unwrap_or(Term(Ty::Js, "undef".into())));
        }
        let outer = std::mem::replace(&mut self.file, method.file);
        let anns = annotations_for_node(self.file, node);
        let value = method.value.clone();
        let result = self.run_callback(st, local, &value, node, &anns);
        self.file = outer;
        result
    }

    pub(super) fn execute_chain(
        &mut self,
        st: &mut State,
        id: usize,
        args: &[Term],
    ) -> Result<Term> {
        if self.induction.is_some() {
            return Err("nested independent closure induction".into());
        }
        let chain = self.chains[&id].clone();
        let seed = &self.methods[chain.base];
        let (seed_file, seed_node, seed_value) = (seed.file, seed.node, seed.value.clone());
        let wrapper = &self.methods[id];
        let wrapper_names = parameters(wrapper.node)?;
        let own = annotations_for_node(wrapper.file, wrapper.node);
        if chain.cycle.is_none()
            && own.is_empty()
            && forwards(wrapper.node, &chain.link, &wrapper_names)
            && !wrapper_names.contains(&chain.link)
        {
            let mut values = args.to_vec();
            values.resize(wrapper_names.len(), Term(Ty::Js, "undef".into()));
            return self.invoke_body(st, chain.base, Term(Ty::Js, "undef".into()), &values);
        }
        let inherited = own.is_empty();
        let mut cases = Vec::new();
        let mut current = id;
        let mut seen = BTreeSet::new();
        while seen.insert(current) {
            let method = &self.methods[current];
            let spec = annotations_for_node(method.file, method.node);
            let edge = self.chains.get(&current).ok_or("missing closure chain edge")?;
            let alternate = if spec.is_empty() && edge.cycle.is_none() {
                annotations_for_node(seed_file, seed_node)
            } else {
                spec
            };
            let contract = Contract::new(method.node, alternate)?;
            if contract.names.contains(&edge.link) {
                return Err("shadowed closure predecessor".into());
            }
            let info =
                (method.file, method.node, method.value.clone(), contract, Some(edge.link.clone()));
            if let Some((handler, key)) = &edge.cycle {
                if info.3.measure.is_none() {
                    return Err("cyclic predecessor requires @decreases".into());
                }
                let loc = method.captures.get(&edge.link).ok_or("missing cyclic capture")?;
                let saved = st.lexical.get(&loc.1).ok_or("lost cyclic capture")?.js()?;
                let value = self.method_value(st, handler, key)?;
                current = self.replacement(&value).ok_or("unknown cycle target")?;
                cases.push(info);
                self.check(st, &format!("(= {saved} {})", value.1));
            } else {
                if chain.cycle.is_some() {
                    return Err("cycle edge needs a measured target".into());
                }
                let seed_spec =
                    Contract::new(seed_node, annotations_for_node(seed_file, seed_node))?;
                if inherited && seed_spec.names != info.3.names {
                    return Err("renamed wrapper needs its own contract".into());
                }
                cases.push(info);
                cases.push((seed_file, seed_node, seed_value, seed_spec, None));
                break;
            }
        }
        if current != id {
            return Err("expected closed predecessor cycle".into());
        }
        let step = cases[0].3.clone();
        let kinds = args
            .iter()
            .take(step.names.len())
            .map(|x| match x.0 {
                Ty::Record | Ty::Array => x.0,
                _ => Ty::Js,
            })
            .collect::<Vec<_>>();
        let outer = self.file;
        for (i, (file, node, receiver, contract, link)) in cases.iter().enumerate() {
            self.file = *file;
            let mut head = st.clone();
            head.path = "true".into();
            self.forget_bindings(&mut head);
            head.heap = self.arbitrary("Heap");
            head.links = self.arbitrary("Links");
            head.sizes = self.arbitrary("Sizes");
            head.base_order = self.arbitrary("Order");
            head.order = "unstamped".into();
            let mut local = head.clone();
            self.chain_bindings(&mut local, contract, &kinds, None)?;
            let mut rank = None;
            if chain.cycle.is_some() {
                let outer_entry = std::mem::replace(&mut self.entry, local.clone());
                self.spec = true;
                rank = Some(self.measure(
                    &local,
                    contract.measure.as_deref().ok_or("missing cycle measure")?,
                )?);
                self.entry = outer_entry;
                self.spec = false;
            }
            if let Some(link) = link {
                local.env.insert(link.clone(), Term(Ty::Predecessor, String::new()));
            }
            let alternatives = if chain.cycle.is_some() {
                vec![cases[(i + 1) % cases.len()].3.clone()]
            } else if inherited {
                vec![step.clone()]
            } else {
                cases.iter().map(|case| case.3.clone()).collect()
            };
            self.induction = Some(Hypothesis { alternatives, kinds: kinds.clone(), rank });
            let mark = self.errors.len();
            self.run_callback(&mut head, local, receiver, *node, &contract.clauses)?;
            if head.shapes != st.shapes
                || self.errors[mark..].iter().any(|(s, _)| s.shapes != st.shapes)
            {
                return Err("chain steps must preserve descriptor layouts".into());
            }
            self.errors.truncate(mark);
            self.induction = None;
        }
        self.file = outer;
        self.chain_summary(st, &step, &kinds, args, None)
    }
}
