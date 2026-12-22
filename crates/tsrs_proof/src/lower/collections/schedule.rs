//! Symbolic ordering of posted tasks and induction over recurring events.
//! The queue is a trusted host capability, never a JS value in the heap.
use super::{
    Annotation, AnnotationKind, Builder, Kind, Node, P, Result, State, Term, Ty,
    annotations_for_node, assigned, check_binding, formula, ident, is_async_function, mentions,
    string_literal_value,
};
use std::fmt::Write as _;

pub(super) fn parameter(node: P<Node>, anns: &[Annotation]) -> Result<Option<&str>> {
    let mut bindings = anns.iter().filter(|a| a.kind == AnnotationKind::Schedule);
    let Some(annotation) = bindings.next() else {
        return Ok(None);
    };
    let name = annotation.text.as_str();
    if bindings.next().is_some()
        || is_async_function(node)
        || anns.iter().any(|a| a.kind == AnnotationKind::Decreases)
    {
        return Err("expected one @schedule on a synchronous, nonrecursive entry".into());
    }
    check_binding(name)?;
    let params =
        node.as_function_declaration().parameters().ok_or("missing scheduler parameter")?;
    let mut matching = params
        .nodes()
        .iter()
        .filter(|p| ident(p.as_parameter_declaration().name()).as_deref() == Ok(name));
    let Some(p) = matching.next() else {
        return Err("@schedule must name a required parameter".into());
    };
    if matching.next().is_some()
        || p.question_token().is_some()
        || p.as_parameter_declaration().initializer().is_some()
        || p.as_parameter_declaration().dot_dot_dot_token().is_some()
    {
        return Err("@schedule must name a required parameter".into());
    }
    Ok(Some(name))
}

struct Job {
    // None denotes the unique high-priority microtask source.
    source: Option<String>,
    parent: Option<usize>,
    actions: Vec<P<Node>>,
}

fn operation(stmt: P<Node>, queue: &str) -> Result<Option<(String, Vec<P<Node>>)>> {
    if stmt.kind() == Kind::ExpressionStatement {
        let expr = stmt.as_expression_statement().expression();
        if expr.kind() == Kind::CallExpression {
            let call = expr.as_call_expression();
            if call.question_dot_token().is_none()
                && call.expression().kind() == Kind::PropertyAccessExpression
            {
                let p = call.expression().as_property_access_expression();
                if p.question_dot_token().is_none() && ident(p.expression()).as_deref() == Ok(queue)
                {
                    return Ok(Some((ident(p.name())?, call.arguments().nodes().to_vec())));
                }
            }
        }
    }
    if mentions(stmt, queue) {
        return Err("queue use must be a standalone registration or drain".into());
    }
    Ok(None)
}

// Callback-local declarations cannot be captured by a later posted job.
// Keep callbacks closed over the entry function's cells only.
fn unsupported(n: P<Node>) -> bool {
    matches!(
        n.kind(),
        Kind::ReturnStatement
            | Kind::VariableStatement
            | Kind::ArrowFunction
            | Kind::FunctionExpression
            | Kind::FunctionDeclaration
            | Kind::NewExpression
            | Kind::ObjectLiteralExpression
            | Kind::ArrayLiteralExpression
            | Kind::TryStatement
            | Kind::ForOfStatement
            | Kind::WhileStatement
            | Kind::AwaitExpression
    ) || (n.kind() == Kind::CallExpression && {
        let callee = n.as_call_expression().expression();
        callee.kind() != Kind::PropertyAccessExpression
            || !matches!(
                ident(callee.as_property_access_expression().name()).as_deref(),
                Ok("get"
                    | "set"
                    | "has"
                    | "add"
                    | "delete"
                    | "clear"
                    | "includes"
                    | "push"
                    | "pop"
                    | "is"
                    | "isNaN")
            )
    }) || n.for_each_child(&mut unsupported)
}

impl Builder {
    // A foreign then getter and every job before resumption can change
    // shared state. Fulfillment and rejection are independent of prior data.
    pub(super) fn await_input(&mut self, st: &mut State, n: P<Node>) -> Result<Term> {
        if !self.async_root
            || self.calls.len() != 1
            || !self.exits.is_empty()
            || self.frame.active()
            || !st.shapes.is_empty()
            || !self.iterations.is_empty()
            || self.rank.is_some()
        {
            return Err(
                "opaque await needs an async collection entry without a frame or dynamic handlers"
                    .into(),
            );
        }
        let operand = n.as_await_expression().expression();
        let name = ident(operand)?;
        if !self.entry.env.contains_key(&name) || st.binding(&name).is_none() {
            return Err("opaque await expects an input binding".into());
        }
        self.opaque_effect(st, None, "await")
    }

    fn register(
        &mut self,
        jobs: &mut Vec<Job>,
        parent: Option<usize>,
        queue: &str,
        method: &str,
        args: &[P<Node>],
    ) -> Result<()> {
        self.spend()?;
        let (source, callback) = match (method, args) {
            ("post" | "on", [source, callback]) if source.kind() == Kind::StringLiteral => (
                Some(string_literal_value(*source).ok_or("expected literal task source")?),
                *callback,
            ),
            ("microtask", [callback]) => (None, *callback),
            _ => {
                return Err(
                    "expected post(source, callback), microtask(callback) or on(source, callback)"
                        .into(),
                );
            }
        };
        if callback.kind() != Kind::ArrowFunction
            || callback.modifiers().is_some()
            || !callback.parameters().is_empty()
        {
            return Err("scheduled callbacks must be synchronous parameterless arrows".into());
        }
        let block = callback.body().ok_or("missing scheduled body")?;
        if block.kind() != Kind::Block {
            return Err("scheduled callback requires a block".into());
        }
        let index = jobs.len();
        if method == "on" && jobs.iter().any(|job| job.source == source) {
            return Err("duplicate event handler".into());
        }
        jobs.push(Job { parent, source, actions: Vec::new() });
        for &stmt in block.as_block().statements().nodes() {
            if let Some((nested, params)) = operation(stmt, queue)? {
                if method == "on"
                    || nested == "on"
                    || !annotations_for_node(self.file, stmt).is_empty()
                {
                    return Err("unsupported nested event registration".into());
                }
                self.register(jobs, Some(index), queue, &nested, &params)?;
            } else {
                if unsupported(stmt) {
                    return Err("unsupported scheduled callback effect".into());
                }
                jobs[index].actions.push(stmt);
            }
        }
        Ok(())
    }

    fn steps(&mut self, mut paths: Vec<State>, actions: &[P<Node>]) -> Result<Vec<State>> {
        for &stmt in actions {
            let mut next = Vec::new();
            for st in paths {
                next.extend(self.statement(st, stmt)?);
            }
            if next.len() > 128 {
                return Err("too many task branches".into());
            }
            paths = next;
        }
        Ok(paths)
    }

    // One symbolic permutation. Each registration time is the position
    // of its parent task (or -1 for synchronous registration).
    fn order(&mut self, jobs: &[Job]) -> Result<Vec<String>> {
        let mut ranks = Vec::new();
        for i in 0..jobs.len() {
            let rank = self.arbitrary("Int");
            self.assume(&format!("(and (<= 0 {rank}) (< {rank} {}))", jobs.len()));
            crate::smt::watch(&mut self.script, &format!("job[{i}].turn"), &rank);
            ranks.push(rank);
        }
        if jobs.len() > 1 {
            self.assume(&format!("(distinct {})", ranks.join(" ")));
        }
        for (i, job) in jobs.iter().enumerate() {
            let a = &ranks[i];
            let arrival = job.parent.map_or("(- 1)", |p| ranks[p].as_str());
            self.assume(&format!("(< {arrival} {a})"));
            for (j, other) in jobs.iter().enumerate() {
                self.spend()?;
                let b = &ranks[j];
                if job.source == other.source && i < j {
                    let later = other.parent.map_or("(- 1)", |p| ranks[p].as_str());
                    // Lexical registration order breaks ties within a parent.
                    self.assume(&format!("(= (< {a} {b}) (<= {arrival} {later}))"));
                } else if job.source.is_none() && other.source.is_some() {
                    self.assume(&format!("(=> (< {arrival} {b}) (< {a} {b}))"));
                }
            }
        }
        Ok(ranks)
    }

    fn drain(&mut self, mut state: State, jobs: &[Job], ranks: &[String]) -> Result<State> {
        // Dispatch only enabled jobs. The guarded joins retain one shared
        // heap and shared mutable bindings at the next turn.
        for turn in 0..jobs.len() {
            let mut paths = Vec::new();
            for (job, rank) in jobs.iter().zip(ranks) {
                self.spend()?;
                let mut branch = state.clone();
                branch.path =
                    self.define("Bool", &format!("(and {} (= {rank} {turn}))", state.path));
                for exit in self.steps(vec![branch], &job.actions)? {
                    paths.push((exit, Term(Ty::Js, "undef".into())));
                }
            }
            self.join(&mut state, paths)?;
        }
        Ok(state)
    }

    fn events(
        &mut self,
        mut state: State,
        jobs: &[Job],
        inv: &[P<Node>],
        body: P<Node>,
    ) -> Result<State> {
        self.invariants(&mut state, inv, false)?;
        self.havoc(&mut state, body);
        self.invariants(&mut state, inv, true)?;
        for job in jobs {
            for mut exit in self.steps(vec![state.clone()], &job.actions)? {
                self.invariants(&mut exit, inv, false)?;
            }
        }
        Ok(state)
    }

    pub(super) fn scheduled(
        &mut self,
        state: State,
        body: P<Node>,
        queue: &str,
    ) -> Result<Vec<State>> {
        // Direct eval could register another job by name without a queue
        // reference anywhere in the parsed body.
        if mentions(body, "eval") {
            return Err("direct eval can escape the isolated task queue".into());
        }
        let _ = writeln!(self.script, ";@schedule direct");
        self.scope.push(body);
        let mut paths = vec![state];
        let mut jobs = Vec::new();
        let mut events = None;
        let mut consumed = false;
        for &stmt in body.as_block().statements().nodes() {
            let Some((method, args)) = operation(stmt, queue)? else {
                paths = self.steps(paths, &[stmt])?;
                continue;
            };
            let annotations = annotations_for_node(self.file, stmt);
            if consumed {
                return Err("only one scheduling phase per function".into());
            }
            if !matches!(method.as_str(), "run" | "drain") {
                if !annotations.is_empty() {
                    return Err("unexpected annotation on task registration".into());
                }
                let recurring = method == "on";
                if events.replace(recurring).is_some_and(|prev| prev != recurring) {
                    return Err("mixing recurring and posted tasks".into());
                }
                self.register(&mut jobs, None, queue, &method, &args)?;
                continue;
            }
            let recurring = method == "run";
            if !args.is_empty() || events != Some(recurring) {
                return Err("missing or incompatible queue registrations".into());
            }
            let mut inv = Vec::new();
            for ann in annotations {
                if ann.kind != AnnotationKind::Invariant || !recurring {
                    return Err("only @invariant before run() is supported".into());
                }
                inv.push(formula(&ann.text)?);
            }
            if recurring && inv.is_empty() {
                return Err("arbitrary event streams require @invariant".into());
            }
            let ranks = if recurring { Vec::new() } else { self.order(&jobs)? };
            for st in &mut paths {
                if !st.shapes.is_empty() {
                    return Err(
                        "dynamic handlers across schedule boundaries are unsupported".into()
                    );
                }
                for (name, value) in &mut st.env {
                    if value.0 != Ty::Binding && assigned(body, name) {
                        let slot = self.fresh();
                        st.lexical.insert(slot.clone(), value.clone());
                        *value = Term(Ty::Binding, slot);
                    }
                }
                *st = if recurring {
                    self.events(st.clone(), &jobs, &inv, body)?
                } else {
                    self.drain(st.clone(), &jobs, &ranks)?
                };
            }
            consumed = true;
        }
        if !consumed {
            return Err("scheduled tasks require an explicit drain() or run()".into());
        }
        self.scope.pop();
        Ok(paths)
    }
}
