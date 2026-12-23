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
        let mut pending = Vec::new();
        for &stmt in block.as_block().statements().nodes() {
            if let Some((nested, params)) = operation(stmt, queue)? {
                if nested == "on" || !annotations_for_node(self.file, stmt).is_empty() {
                    return Err("unsupported nested event registration".into());
                }
                if self.total_queue.is_some()
                    && matches!(nested.as_str(), "resolveWhen" | "rejectWhen")
                {
                    if params.iter().any(|&v| unsupported(v) || mentions(v, queue)) {
                        return Err("expected pure settlement arguments".into());
                    }
                    jobs[index].actions.push(stmt);
                } else {
                    if method == "on" {
                        if nested != "microtask" {
                            return Err(
                                "only microtasks may be registered by a recurring source".into()
                            );
                        }
                        self.register(&mut pending, None, queue, &nested, &params)?;
                        continue;
                    }
                    self.register(jobs, Some(index), queue, &nested, &params)?;
                }
            } else {
                if unsupported(stmt) {
                    return Err("unsupported scheduled callback effect".into());
                }
                jobs[index].actions.push(stmt);
            }
        }
        // Close each recurring turn under the microtask checkpoint. All
        // roots precede the jobs they enqueue, preserving registration FIFO.
        if !pending.is_empty() {
            if pending.iter().any(|j| j.source.is_some()) {
                return Err("posted task inside recurring microtask".into());
            }
            let mut queue = std::collections::VecDeque::from_iter(
                (0..pending.len()).filter(|&i| pending[i].parent.is_none()),
            );
            while let Some(i) = queue.pop_front() {
                jobs[index].actions.append(&mut pending[i].actions);
                for (j, child) in pending.iter().enumerate() {
                    self.spend()?;
                    if child.parent == Some(i) {
                        queue.push_back(j);
                    }
                }
            }
        }
        Ok(())
    }

    fn settle_task(&mut self, st: &mut State, stmt: P<Node>) -> Result<bool> {
        let Some(queue) = &self.total_queue else { return Ok(false) };
        let Some((method, args)) = operation(stmt, queue)? else { return Ok(false) };
        let (guard, value) = match (method.as_str(), args.as_slice()) {
            ("resolveWhen", [condition, value]) => (*condition, Some(*value)),
            ("rejectWhen", [condition]) => (*condition, None),
            _ => return Err("unsupported settlement".into()),
        };
        // Both arguments are evaluated even if another task already won.
        let enabled = self.cond(st, guard)?;
        let outcome =
            if let Some(v) = value { format!("(bit {})", self.cond(st, v)?) } else { "nil".into() };
        let old = &st.lexical["@promise"].1;
        let next =
            self.define("V", &format!("(ite (and (= {old} undef) {enabled}) {outcome} {old})"));
        st.lexical.insert("@promise".into(), Term(Ty::Js, next));
        Ok(true)
    }

    fn complete_tasks(
        &mut self,
        paths: Vec<State>,
        stmt: P<Node>,
        queue: &str,
    ) -> Result<Vec<State>> {
        let expr = stmt.as_return_statement().expression().ok_or("expected queue.result()")?;
        if expr.kind() != Kind::CallExpression {
            return Err("expected queue.result()".into());
        }
        let call = expr.as_call_expression();
        let target = call.expression();
        if !call.arguments().nodes().is_empty()
            || call.question_dot_token().is_some()
            || target.kind() != Kind::PropertyAccessExpression
        {
            return Err("expected queue.result()".into());
        }
        let p = target.as_property_access_expression();
        if p.question_dot_token().is_some()
            || ident(p.expression())? != queue
            || ident(p.name())? != "result"
            || !annotations_for_node(self.file, stmt).is_empty()
        {
            return Err("expected queue.result() without annotations".into());
        }
        // A synchronous throw before result() never delivers a promise.
        for (err, _) in std::mem::take(&mut self.errors) {
            self.check(&err, "false");
        }
        for mut st in paths {
            let outcome = st.lexical["@promise"].1.clone();
            self.check(&st, &format!("(not (= {outcome} undef))"));
            let mut err = st.clone();
            err.path = self.define("Bool", &format!("(and {} (= {outcome} nil))", st.path));
            self.errors.push((err, Term(Ty::Js, "nil".into())));
            st.path = self.define("Bool", &format!("(and {} ((_ is bit) {outcome}))", st.path));
            self.finish(st, Term(Ty::Js, outcome))?;
        }
        self.scope.pop();
        Ok(Vec::new())
    }

    fn steps(&mut self, mut paths: Vec<State>, actions: &[P<Node>]) -> Result<Vec<State>> {
        for &stmt in actions {
            let mut next = Vec::new();
            for mut st in paths {
                if self.settle_task(&mut st, stmt)? {
                    next.push(st);
                } else {
                    next.extend(self.statement(st, stmt)?);
                }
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
        for (i, job) in jobs.iter().enumerate() {
            let source = serde_json::to_string(&job.source).map_err(|e| e.to_string())?;
            let _ = writeln!(self.script, ";@source {}", source.replace(';', "\\u003b"));
            let rank = self.arbitrary("Int");
            let _ = writeln!(self.script, ";@couple {rank} job {i} {:?}", job.parent);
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
            let outcome = state.lexical.get("@promise").map_or("undef", |v| v.1.as_str());
            self.observe(&state, "turn", outcome);
        }
        Ok(state)
    }

    // At a recurring boundary only the promoted lexical locations can
    // change across turns. Use source names, never the fresh SSA numbers,
    // to relate these locations between two executions.
    fn event_point(
        &mut self,
        st: &State,
        phase: &str,
        source: Option<&str>,
        thrown: Option<&Term>,
    ) {
        if !crate::smt::recording() {
            return;
        }
        let mut cells = std::collections::BTreeMap::new();
        for (name, value) in &st.env {
            if value.0 == Ty::Binding
                && let Some(v) = st.binding(name).and_then(|v| v.js().ok())
            {
                cells.insert(name, v);
            }
        }
        let outcome = st.lexical.get("@promise");
        if cells.len() + usize::from(outcome.is_some()) != st.lexical.len()
            || !self.proxies.is_empty()
            || !self.methods.is_empty()
            || !st.shapes.is_empty()
        {
            self.script.push_str(";@abstract event-captures\n");
            return;
        }
        let Ok(value) = thrown.or(outcome).map(Term::js).transpose() else {
            self.script.push_str(";@abstract event-outcome\n");
            return;
        };
        let value = value.as_deref().unwrap_or("undef");
        let point =
            [phase, &st.path, value, &st.heap, &st.sizes, &st.links, &st.order, &st.base_order];
        let encoded =
            serde_json::to_string(&(source, point, cells)).expect("serializable event state");
        let _ = writeln!(self.script, ";@event {}", encoded.replace(';', "\\u003b"));
    }

    fn recurring_head(&mut self, st: &mut State, inv: &[P<Node>], body: P<Node>) -> Result<()> {
        let total = self.total_queue.is_some();
        self.event_point(st, if total { "untilSettled" } else { "run" }, None, None);
        self.invariants(st, inv, false)?;
        if crate::smt::recording() {
            self.script.push_str(";@head-start\n");
        }
        self.havoc(st, body);
        if total {
            st.lexical.insert("@promise".into(), Term(Ty::Js, "undef".into()));
        }
        if crate::smt::recording() {
            self.script.push_str(";@head-end\n");
        }
        self.invariants(st, inv, true)?;
        self.event_point(st, "head", None, None);
        Ok(())
    }

    fn recurring_step(&mut self, state: &State, job: &Job) -> Result<Vec<State>> {
        let errors = self.errors.len();
        let paths = self.steps(vec![state.clone()], &job.actions)?;
        if crate::smt::recording() {
            if paths.is_empty() && (errors == self.errors.len() || self.total_queue.is_some()) {
                self.script.push_str(";@abstract missing-event\n");
            }
            // A throw during run terminates this particular event trace. The
            // @total case instead checks synchronous throws infeasible before
            // returning the promise, so only normal paths may be observed.
            if self.total_queue.is_none() {
                for i in errors..self.errors.len() {
                    let (st, value) = self.errors[i].clone();
                    self.event_point(&st, "throw", job.source.as_deref(), Some(&value));
                }
            }
            for exit in &paths {
                self.event_point(exit, "step", job.source.as_deref(), None);
            }
        }
        Ok(paths)
    }

    fn events(
        &mut self,
        mut state: State,
        jobs: &[Job],
        inv: &[P<Node>],
        body: P<Node>,
    ) -> Result<State> {
        self.recurring_head(&mut state, inv, body)?;
        for job in jobs {
            for mut exit in self.recurring_step(&state, job)? {
                self.invariants(&mut exit, inv, false)?;
            }
        }
        Ok(state)
    }

    // Every choice from an arbitrary pending head must either settle or
    // strictly decrease one common natural number. No fairness between
    // sources is needed, even for an infinite stream of one source.
    fn until_settled(
        &mut self,
        mut state: State,
        jobs: &[Job],
        inv: &[P<Node>],
        body: P<Node>,
        rank: &str,
    ) -> Result<Vec<State>> {
        self.recurring_head(&mut state, inv, body)?;
        let before = self.measure(&state, rank)?;
        let mut completed = Vec::new();
        for job in jobs {
            for mut exit in self.recurring_step(&state, job)? {
                let pending = format!("(= {} undef)", exit.lexical["@promise"].1);
                let mut next = exit.clone();
                next.path = self.define("Bool", &format!("(and {} {pending})", exit.path));
                self.invariants(&mut next, inv, false)?;
                let after = self.measure(&next, rank)?;
                self.check(&next, &format!("(< {after} {before})"));
                exit.path = self.define("Bool", &format!("(and {} (not {pending}))", exit.path));
                completed.push(exit);
            }
        }
        Ok(completed)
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
        let mut state = state;
        if self.total_queue.is_some() {
            state.lexical.insert("@promise".into(), Term(Ty::Js, "undef".into()));
        }
        self.scope.push(body);
        let mut paths = vec![state];
        let mut jobs = Vec::new();
        let mut events = None;
        let mut consumed = false;
        for &stmt in body.as_block().statements().nodes() {
            if self.total_queue.is_some() && consumed && stmt.kind() == Kind::ReturnStatement {
                return self.complete_tasks(paths, stmt, queue);
            }
            let Some((method, args)) = operation(stmt, queue)? else {
                if self.total_queue.is_some() {
                    return Err("@total expects queue operations and return queue.result()".into());
                }
                paths = self.steps(paths, &[stmt])?;
                continue;
            };
            let annotations = annotations_for_node(self.file, stmt);
            if consumed {
                return Err("only one scheduling phase per function".into());
            }
            if !matches!(method.as_str(), "run" | "drain" | "untilSettled") {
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
            let progress = method == "untilSettled";
            let recurring = method == "run" || progress;
            if recurring && progress != self.total_queue.is_some() {
                return Err("untilSettled requires @total, run requires a partial contract".into());
            }
            if !args.is_empty() || events != Some(recurring) {
                return Err("missing or incompatible queue registrations".into());
            }
            let mut inv = Vec::new();
            let mut measure = None;
            for ann in annotations {
                if progress && ann.kind == AnnotationKind::Decreases && measure.is_none() {
                    measure = Some(ann.text);
                    continue;
                }
                if ann.kind != AnnotationKind::Invariant || !recurring {
                    return Err("only @invariant before run() is supported".into());
                }
                inv.push(formula(&ann.text)?);
            }
            if progress && measure.is_none() {
                return Err("untilSettled requires @decreases".into());
            }
            if recurring && !progress && inv.is_empty() {
                return Err("arbitrary event streams require @invariant".into());
            }
            if recurring {
                self.script.push_str(";@abstract recurring\n");
            }
            let ranks = if recurring { Vec::new() } else { self.order(&jobs)? };
            let mut completed = Vec::new();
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
                if let Some(rank) = &measure {
                    completed.extend(self.until_settled(st.clone(), &jobs, &inv, body, rank)?);
                    continue;
                }
                *st = if recurring {
                    self.events(st.clone(), &jobs, &inv, body)?
                } else {
                    self.drain(st.clone(), &jobs, &ranks)?
                };
            }
            if progress {
                paths = completed;
            }
            consumed = true;
        }
        if self.total_queue.is_some() {
            return Err("@total requires return queue.result()".into());
        }
        if !consumed {
            return Err("scheduled tasks require an explicit drain() or run()".into());
        }
        self.scope.pop();
        Ok(paths)
    }
}
