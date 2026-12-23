//! Explicit thenable assimilation for a local, drained FIFO.
//! A resolver pair shares a single pending continuation. Invoking resolve
//! consumes it before reading .then, even when the new value is still pending.
use super::super::{builtin, is_async_function, lower_expression_node, scalar_constant};
use super::{
    Handle, Kind, Node, P, Reactions, Stmt, Types, immediate_await, lookup, member_call,
    promise_argument, reaction_body, update,
};
use std::collections::VecDeque;

type Links = Vec<(Option<Reactions>, Option<Reactions>)>;
type Result<T> = std::result::Result<T, String>;

fn unwrap(mut n: P<Node>) -> P<Node> {
    loop {
        n = match n.kind() {
            Kind::ParenthesizedExpression => n.as_parenthesized_expression().expression(),
            Kind::AsExpression => n.as_as_expression().expression(),
            _ => return n,
        };
    }
}

fn member(n: P<Node>) -> Option<P<Node>> {
    if n.kind() != Kind::ObjectLiteralExpression {
        return None;
    }
    let mut found = None;
    for &property in n.as_object_literal_expression().properties().nodes() {
        let key = property.name()?;
        if key.kind() != Kind::Identifier {
            return None;
        }
        match key.as_identifier().text() {
            "then" if found.is_none() => found = Some(property),
            "then" | "__proto__" => return None,
            _ if property.kind() == Kind::PropertyAssignment
                && scalar_constant(unwrap(property.as_property_assignment().initializer())) => {}
            _ => return None,
        }
    }
    let m = found?;
    match m.kind() {
        Kind::MethodDeclaration | Kind::GetAccessor => Some(m),
        Kind::PropertyAssignment => {
            let value = unwrap(m.as_property_assignment().initializer());
            matches!(value.kind(), Kind::ArrowFunction | Kind::FunctionExpression).then_some(value)
        }
        _ => None,
    }
}

pub(super) fn thenable(n: P<Node>, types: &Types<'_>) -> Option<Handle> {
    let value = unwrap(n);
    if let Some(handle @ Handle::Thenable { .. }) = lookup(types, value) {
        return Some(handle);
    }
    Some(Handle::Thenable { member: member(value)?, scope: types.scopes.borrow().len() })
}

struct Adoption {
    links: Links,
    ancestors: Vec<P<Node>>,
}

struct Resolver {
    names: Vec<String>,
    pending: Option<Adoption>,
}

#[derive(Clone, Copy)]
enum Invocation {
    // Only the original synchronous invocation can implicitly reject the adopted promise.
    Method,
    Deferred,
    Async,
}

enum Job {
    Resume,
    Reaction(Reactions),
    Conditional { guard: String, yes: Vec<P<Node>>, no: Vec<P<Node>> },
    Invoke { id: usize, steps: Vec<P<Node>>, context: Invocation },
}

#[derive(Default)]
pub(super) struct Queue {
    ready: VecDeque<Job>,
    resolvers: Vec<Resolver>,
}

fn queued_callback(expr: P<Node>, types: &Types<'_>) -> Option<P<Node>> {
    if expr.kind() != Kind::CallExpression {
        return None;
    }
    let c = expr.as_call_expression();
    let callee = c.expression();
    if c.question_dot_token().is_some() {
        return None;
    }
    let direct = callee.kind() == Kind::Identifier
        && callee.as_identifier().text() == "queueMicrotask"
        && builtin("queueMicrotask", types);
    if !direct
        && !member_call(expr).is_some_and(|(owner, method, _)| {
            method == "then"
                && promise_argument(owner, "resolve", types).is_some_and(scalar_constant)
        })
    {
        return None;
    }
    let [arrow] = c.arguments().nodes() else {
        return None;
    };
    Some(*arrow)
}

fn handler(method: P<Node>, types: &Types<'_>) -> Result<(Vec<String>, Vec<P<Node>>)> {
    if (method.modifiers().is_some() && !is_async_function(method))
        || !matches!(
            method.kind(),
            Kind::MethodDeclaration | Kind::ArrowFunction | Kind::FunctionExpression
        )
        || (method.kind() == Kind::MethodDeclaration
            && method.as_method_declaration().asterisk_token().is_some())
        || (method.kind() == Kind::FunctionExpression
            && (method.name().is_some()
                || method.as_function_expression().asterisk_token().is_some()))
        || method.parameters().len() > 2
    {
        return Err("unsupported thenable method".into());
    }
    let mut names = Vec::new();
    for p in method.parameters() {
        let param = p.as_parameter_declaration();
        if param.name().kind() != Kind::Identifier
            || param.initializer().is_some()
            || param.dot_dot_dot_token().is_some()
        {
            return Err("unsupported resolver binding".into());
        }
        let name = param.name().as_identifier().text();
        if types.is_bound(name)
            || names.iter().any(|id| id == name)
            || matches!(name, "this" | "queueMicrotask" | "Promise")
        {
            return Err("shadowed resolver binding".into());
        }
        names.push(name.to_owned());
    }
    let body = method.body().ok_or("missing thenable body")?;
    let steps = if body.kind() == Kind::Block {
        body.as_block().statements().nodes().to_vec()
    } else {
        vec![body]
    };
    Ok((names, steps))
}

impl Queue {
    pub(super) fn is_empty(&self) -> bool {
        self.ready.is_empty()
    }

    // A missing handler is a forwarding job. A callback in this subset
    // completes with undefined. Returning another promise is unsupported.
    fn settle(&mut self, links: Links, rejected: bool) -> Result<()> {
        self.forward(links, rejected, &[])
    }

    fn forward(&mut self, links: Links, mut rejected: bool, mut getter: &[P<Node>]) -> Result<()> {
        let mut jobs = Reactions::new();
        for (ok, err) in links.into_iter().rev() {
            if let Some(steps) = if rejected { err } else { ok } {
                rejected = false;
                getter = &[];
                jobs.extend(steps);
            } else {
                // A missing fulfillment handler propagates the original object.
                // Resolving the derived promise reads its non-callable then
                // getter again. Rejection forwarding never assimilates a reason.
                jobs.push_back(getter.to_vec());
            }
        }
        if rejected {
            return Err("unhandled rejected reaction".into());
        }
        if jobs.is_empty() {
            self.ready.push_back(Job::Resume);
        } else {
            self.ready.push_back(Job::Reaction(jobs));
        }
        Ok(())
    }

    fn adopt(
        &mut self,
        value: P<Node>,
        mut adoption: Adoption,
        types: &Types<'_>,
        out: &mut Vec<Stmt>,
    ) -> Result<()> {
        let value = unwrap(value);
        if scalar_constant(value) {
            return self.settle(adoption.links, false);
        }
        let Some(Handle::Thenable { member, scope }) = thenable(value, types) else {
            return Err("expected a closed local thenable".into());
        };
        if scope != types.scopes.borrow().len() {
            return Err("thenable used outside its capture scope".into());
        }
        if adoption.ancestors.contains(&member) {
            return Err("cyclic thenable adoption".into());
        }
        adoption.ancestors.push(member);
        // Get(value,"then") runs in the caller, before the queued method.
        let method = if member.kind() == Kind::GetAccessor {
            let body = member.body().ok_or("missing then getter body")?;
            let (last, steps) = body
                .as_block()
                .statements()
                .nodes()
                .split_last()
                .ok_or("missing then getter return")?;
            for &step in steps {
                if step.kind() != Kind::ExpressionStatement || !types.annotations(step).is_empty() {
                    return Err("unsupported then getter statement".into());
                }
                let expr = step.as_expression_statement().expression();
                if !update(expr, types) {
                    return Err("unsupported then getter effect".into());
                }
                out.extend(lower_expression_node(expr, types)?);
            }
            if !types.annotations(*last).is_empty() {
                return Err("unexpected then getter annotation".into());
            }
            if last.kind() == Kind::ThrowStatement
                && scalar_constant(last.as_throw_statement().expression())
            {
                return self.settle(adoption.links, true);
            }
            if last.kind() != Kind::ReturnStatement {
                return Err("expected then getter return".into());
            }
            let returned =
                unwrap(last.as_return_statement().expression().ok_or("missing then getter value")?);
            if scalar_constant(returned) {
                return self.forward(adoption.links, false, steps);
            }
            returned
        } else {
            member
        };
        let (names, steps) = handler(method, types)?;
        let id = self.resolvers.len();
        self.resolvers.push(Resolver { names, pending: Some(adoption) });
        let context =
            if is_async_function(method) { Invocation::Async } else { Invocation::Method };
        self.ready.push_back(Job::Invoke { id, steps, context });
        Ok(())
    }

    pub(super) fn register(
        &mut self,
        expr: P<Node>,
        types: &Types<'_>,
        out: &mut Vec<Stmt>,
    ) -> Result<bool> {
        if let Some(arrow) = queued_callback(expr, types)
            && let Some(jobs) = reaction_body(arrow, types, true)
        {
            self.ready.push_back(Job::Reaction(jobs));
            return Ok(true);
        }
        let mut links = Vec::new();
        let mut cursor = expr;
        loop {
            if let Some(value) = promise_argument(cursor, "resolve", types) {
                if links.is_empty() {
                    return Ok(false);
                }
                if !scalar_constant(unwrap(value)) && thenable(value, types).is_none() {
                    return Ok(false);
                }
                self.adopt(value, Adoption { links, ancestors: Vec::new() }, types, out)?;
                return Ok(true);
            }
            if promise_argument(cursor, "reject", types).is_some_and(scalar_constant) {
                if links.is_empty() {
                    return Ok(false);
                }
                self.settle(links, true)?;
                return Ok(true);
            }
            let Some((owner, name, args)) = member_call(cursor) else {
                return Ok(false);
            };
            let parse = |arrow| reaction_body(arrow, types, links.is_empty());
            let pair = match (name.as_str(), args.as_slice()) {
                ("then", [ok]) if let Some(body) = parse(*ok) => (Some(body), None),
                ("then", [ok, err]) if let (Some(a), Some(b)) = (parse(*ok), parse(*err)) => {
                    (Some(a), Some(b))
                }
                ("catch", [err]) if let Some(body) = parse(*err) => (None, Some(body)),
                _ => return Ok(false),
            };
            links.push(pair);
            cursor = owner;
        }
    }

    // Resolve a scalar on each branch. Since each handler occupies exactly
    // one slot, we can join the two queues without guessing a dispatch order.
    fn conditional(
        &mut self,
        id: usize,
        stmt: P<Node>,
        types: &Types<'_>,
        out: &mut Vec<Stmt>,
    ) -> Result<()> {
        let branch = stmt.as_if_statement();
        let guard = unwrap(branch.expression());
        if guard.kind() != Kind::Identifier
            || types.lookup(guard.as_identifier().text()) != Some(super::Type::Boolean)
        {
            return Err("expected a captured Boolean settlement guard".into());
        }
        let resolver = &mut self.resolvers[id];
        let choice = |mut node: P<Node>| -> Result<usize> {
            if node.kind() == Kind::Block {
                let [only] = node.as_block().statements().nodes() else {
                    return Err("expected a single settlement".into());
                };
                node = *only;
            }
            if node.kind() != Kind::ExpressionStatement || !types.annotations(node).is_empty() {
                return Err("expected direct branch settlement".into());
            }
            let expr = node.as_expression_statement().expression();
            if expr.kind() != Kind::CallExpression {
                return Err("expected resolver".into());
            }
            let call = expr.as_call_expression();
            if call.question_dot_token().is_some()
                || call.expression().kind() != Kind::Identifier
                || !call.arguments().nodes().iter().all(|v| scalar_constant(unwrap(*v)))
            {
                return Err("expected a scalar branch settlement".into());
            }
            resolver
                .names
                .iter()
                .position(|name| name == call.expression().as_identifier().text())
                .ok_or_else(|| "unknown branch resolver".into())
        };
        let yes = choice(branch.then_statement())?;
        let no = choice(branch.else_statement().ok_or("missing settlement branch")?)?;
        let Some(pending) = resolver.pending.take() else {
            return Ok(());
        };
        let [(ok, err)] = pending.links.as_slice() else {
            return Err("expected a single reaction pair".into());
        };
        let handler = |index| {
            let chain = if index == 0 { ok } else { err };
            chain
                .as_ref()
                .filter(|c| c.len() == 1)
                .map(|c| c[0].clone())
                .ok_or("expected a synchronous reaction")
        };
        // Snapshot now. An intervening microtask can change the binding
        // before either reaction runs.
        let guard = super::capture(
            types,
            out,
            super::Type::Boolean,
            super::Expr::Bool(super::BoolExpr::Var(guard.as_identifier().text().to_owned())),
        );
        self.ready.push_back(Job::Conditional { guard, yes: handler(yes)?, no: handler(no)? });
        Ok(())
    }

    fn invoke(
        &mut self,
        id: usize,
        steps: Vec<P<Node>>,
        context: Invocation,
        types: &Types<'_>,
        out: &mut Vec<Stmt>,
    ) -> Result<()> {
        let mut steps = steps.into_iter();
        while let Some(stmt) = steps.next() {
            if !types.annotations(stmt).is_empty() {
                return Err("unexpected resolver annotation".into());
            }
            if stmt.kind() == Kind::IfStatement && steps.len() == 0 {
                return self.conditional(id, stmt, types, out);
            }
            if stmt.kind() == Kind::ThrowStatement {
                if steps.len() != 0
                    || !matches!(context, Invocation::Method)
                    || !scalar_constant(stmt.as_throw_statement().expression())
                {
                    return Err("unsupported asynchronous throw".into());
                }
                if let Some(pending) = self.resolvers[id].pending.take() {
                    self.settle(pending.links, true)?;
                }
                break;
            }
            let expr = match stmt.kind() {
                Kind::ExpressionStatement => stmt.as_expression_statement().expression(),
                Kind::CallExpression => stmt,
                Kind::ReturnStatement if steps.len() == 0 => {
                    let Some(value) = stmt.as_return_statement().expression() else {
                        break;
                    };
                    value
                }
                _ => return Err("unsupported resolver statement".into()),
            };
            if update(expr, types) {
                out.extend(lower_expression_node(expr, types)?);
                continue;
            }
            if matches!(context, Invocation::Async) && immediate_await(expr, types) {
                // The continuation keeps the same resolver pair. Sibling jobs may
                // have won the race by the time it resumes.
                self.ready.push_back(Job::Invoke { id, steps: steps.collect(), context });
                break;
            }
            if let Some(arrow) = queued_callback(expr, types) {
                if arrow.kind() != Kind::ArrowFunction
                    || !arrow.parameters().is_empty()
                    || (arrow.modifiers().is_some() && !is_async_function(arrow))
                {
                    return Err("expected a parameterless resolver callback".into());
                }
                let body = arrow.as_arrow_function().body().ok_or("missing resolver callback")?;
                let steps = if body.kind() == Kind::Block {
                    body.as_block().statements().nodes().to_vec()
                } else {
                    vec![body]
                };
                let context =
                    if is_async_function(arrow) { Invocation::Async } else { Invocation::Deferred };
                self.ready.push_back(Job::Invoke { id, steps, context });
                continue;
            }
            if expr.kind() != Kind::CallExpression {
                return Err("expected a resolve or reject call".into());
            }
            let c = expr.as_call_expression();
            if c.question_dot_token().is_some() || c.expression().kind() != Kind::Identifier {
                return Err("expected direct resolver invocation".into());
            }
            let name = c.expression().as_identifier().text();
            let reject = self.resolvers[id]
                .names
                .iter()
                .position(|id| id == name)
                .ok_or("unknown resolver")?
                == 1;
            // ECMAScript resolver functions consume only the first value.
            // All trailing arguments still evaluate, even after settlement.
            let args = c.arguments().nodes();
            if args.iter().skip(1).any(|x| !scalar_constant(unwrap(*x))) {
                return Err("unsupported resolver argument effect".into());
            }
            // These reactions ignore the payload. A read of an initialized
            // scalar cannot trigger another then getter or change the queue.
            let arg = args.first().copied().map(unwrap).filter(|v| {
                v.kind() != Kind::Identifier
                    || !matches!(
                        types.lookup(v.as_identifier().text()),
                        Some(crate::ir::Type::Number | crate::ir::Type::Boolean)
                    )
            });
            // Evaluate only effect-free arguments on the ignored path.
            if (reject || self.resolvers[id].pending.is_none())
                && arg.is_some_and(|v| !scalar_constant(v))
            {
                return Err("unsupported rejection or late settlement argument".into());
            }
            if let Some(pending) = self.resolvers[id].pending.take() {
                if !reject && let Some(value) = arg {
                    self.adopt(value, pending, types, out)?;
                } else {
                    self.settle(pending.links, reject)?;
                }
            }
        }
        Ok(())
    }

    // Awaiting a thenable installs the continuation on its promise. This
    // differs from awaiting a scalar: only settlement can enqueue Resume.
    pub(super) fn wait_for(
        &mut self,
        expr: P<Node>,
        types: &Types<'_>,
        out: &mut Vec<Stmt>,
    ) -> Result<bool> {
        if expr.kind() != Kind::AwaitExpression {
            return Ok(false);
        }
        let arg = unwrap(expr.as_await_expression().expression());
        let value = promise_argument(arg, "resolve", types).unwrap_or(arg);
        if thenable(value, types).is_none() {
            return Ok(false);
        }
        self.adopt(value, Adoption { links: Vec::new(), ancestors: Vec::new() }, types, out)?;
        out.push(Stmt::Expr(super::Expr::Await(Box::new(super::Expr::Num(
            super::NumExpr::Const(0),
        )))));
        self.drain(types, out)?;
        Ok(true)
    }

    pub(super) fn checkpoint(&mut self, types: &Types<'_>, out: &mut Vec<Stmt>) -> Result<()> {
        self.ready.push_back(Job::Resume);
        self.drain(types, out)
    }

    fn drain(&mut self, types: &Types<'_>, out: &mut Vec<Stmt>) -> Result<()> {
        loop {
            let job =
                self.ready.pop_front().ok_or("unresolved thenable before await continuation")?;
            match job {
                Job::Resume => break,
                Job::Invoke { id, steps, context } => {
                    self.invoke(id, steps, context, types, out)?;
                }
                Job::Conditional { guard, yes, no } => {
                    let effects = |steps: Vec<P<Node>>| -> Result<Vec<Stmt>> {
                        let mut body = Vec::new();
                        for step in steps {
                            if step.kind() != Kind::ExpressionStatement
                                || !types.annotations(step).is_empty()
                            {
                                return Err("unsupported conditional reaction statement".into());
                            }
                            let action = step.as_expression_statement().expression();
                            if !update(action, types) {
                                return Err("unsupported conditional reaction effect".into());
                            }
                            body.extend(lower_expression_node(action, types)?);
                        }
                        Ok(body)
                    };
                    out.push(Stmt::If {
                        cond: super::BoolExpr::Var(guard),
                        then_branch: effects(yes)?,
                        else_branch: effects(no)?,
                    });
                }
                Job::Reaction(mut chain) => {
                    let steps = chain.pop_front().ok_or("empty reaction chain")?;
                    for step in steps {
                        if step.kind() != Kind::ExpressionStatement
                            || !types.annotations(step).is_empty()
                        {
                            return Err("unsupported microtask statement".into());
                        }
                        let action = step.as_expression_statement().expression();
                        if update(action, types) {
                            out.extend(lower_expression_node(action, types)?);
                        } else if !self.register(action, types, out)? {
                            return Err("unsupported microtask effect".into());
                        }
                    }
                    if !chain.is_empty() {
                        self.ready.push_back(Job::Reaction(chain));
                    }
                }
            }
        }
        if self.ready.is_empty() && self.resolvers.iter().any(|r| r.pending.is_some()) {
            return Err("unresolved thenable after draining its jobs".into());
        }
        Ok(())
    }
}
