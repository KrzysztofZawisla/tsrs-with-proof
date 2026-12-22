//! Simultaneous coinduction at matching scalar loop heads. The bounded
//! fallback uses only actual entries, never a speculative induction state.
mod flow;

use super::{BoolExpr, Env, Function, Path, Query, Stmt, Type, solve, watch};
use flow::{Frontier, Graph};
use std::collections::BTreeMap;
use std::fmt::Write as _;

fn check(q: &Query<'_>, bad: &[String], witness: Option<(&str, &str)>) -> Result<(), String> {
    // Private heap accesses introduce guarded bounds obligations. Prove
    // these separately, before interpreting a model as an output difference.
    if !q.failures.is_empty() {
        obligation(q, &q.failures, None).map_err(|why| {
            if why.starts_with("Z3 found a counterexample") {
                "could not establish private heap bounds or scalar assertions".to_owned()
            } else {
                why
            }
        })?;
    }
    obligation(q, bad, witness)
}

fn obligation(q: &Query<'_>, bad: &[String], witness: Option<(&str, &str)>) -> Result<(), String> {
    if bad.is_empty() {
        return Err("unsupported loop side conditions".into());
    }
    // A violated induction obligation or reachable frontier is not a
    // counterexample. Request models only for concrete paired returns.
    let mut script = if let Some((x, y)) = witness {
        let mut script = q.script.clone();
        watch(&mut script, "before", x);
        watch(&mut script, "after", y);
        script
    } else {
        q.script.split_inclusive('\n').filter(|s| !s.starts_with(";@watch ")).collect()
    };
    let _ = writeln!(script, "(assert (or {}))\n{}", bad.join(" "), q.check_command());
    if script.len() > 2_000_000 {
        return Err("loop comparison budget exceeded".into());
    }
    let mut warnings = vec![];
    solve(&script, &mut warnings)?;
    warnings.first().map_or(Ok(()), |w| Err(w.clone()))
}

fn same_shape(a: &Env, b: &Env) -> Result<(), String> {
    if !a.iter().map(|(k, (ty, _))| (k, ty)).eq(b.iter().map(|(k, (ty, _))| (k, ty))) {
        return Err("loop bindings or sorts differ".into());
    }
    Ok(())
}

#[derive(Default)]
struct Product {
    heads: BTreeMap<usize, Env>,
    pending: Vec<usize>,
    bad: Vec<String>,
}

impl Product {
    // Both sides must make the same observation: return the same value or
    // reach the same cut with equal bindings. Matching the guards is essential:
    // an infinite execution on one side must not match a return on the other.
    fn relate(&mut self, a: &Frontier, b: &Frontier) -> Result<(), String> {
        match (&a.result, &b.result) {
            (Some((g, _)), Some((h, _))) => {
                self.bad.push(format!("(distinct {g} {h})"));
                self.bad.push(a.difference(b));
            }
            (Some((guard, _)), None) | (None, Some((guard, _))) => self.bad.push(guard.clone()),
            (None, None) => {}
        }
        for (&id, (s, g)) in &a.heads {
            let Some((t, h)) = b.heads.get(&id) else {
                self.bad.push(g.clone());
                continue;
            };
            same_shape(s, t)?;
            if let Some(head) = self.heads.get(&id) {
                same_shape(s, head)?;
            } else {
                self.heads.insert(id, s.clone());
                self.pending.push(id);
            }
            self.bad.push(format!("(distinct {g} {h})"));
            for (name, (_, x)) in s {
                let y = &t[name].1;
                if x != y {
                    self.bad.push(format!("(and {g} {h} (distinct {x} {y}))"));
                }
            }
        }
        for (id, (_, h)) in &b.heads {
            if !a.heads.contains_key(id) {
                self.bad.push(h.clone());
            }
        }
        Ok(())
    }
}

fn induct(q: &mut Query<'_>, a: &Graph<'_>, b: &Graph<'_>, env: &Env) -> Result<(), String> {
    let mut proof = Product::default();
    proof.relate(&a.start(q, env)?, &b.start(q, env)?)?;
    while let Some(id) = proof.pending.pop() {
        // Check every encountered pair once from an arbitrary shared state.
        // Its exits may reach siblings, nested loops or enclosing heads.
        // No source invariant, rank or assumption about termination is used.
        let mut head = proof.heads[&id].clone();
        for (ty, symbol) in head.values_mut() {
            *symbol = q.define(*ty, None)?;
        }
        let mut step = |graph: &Graph<'_>| -> Result<_, String> {
            let mut out = Frontier::default();
            graph.resume(q, id, (head.clone(), "true".into()), &mut out)?;
            Ok(out)
        };
        proof.relate(&step(a)?, &step(b)?)?;
    }
    check(q, &proof.bad, None)
}

fn bounded(q: &mut Query<'_>, a: &Graph<'_>, b: &Graph<'_>, env: &Env) -> Result<(), String> {
    let mut left = a.start(q, env)?;
    let mut right = b.start(q, env)?;
    // One unit advances a path through one loop test, at any nesting level.
    // Retain earlier returns so different iteration counts can still match.
    for depth in 1..=20 {
        left.advance(a, q)?;
        right.advance(b, q)?;
        let finished = left.heads.is_empty() && right.heads.is_empty();
        if !finished && !matches!(depth, 1 | 2 | 5 | 10 | 20) {
            continue;
        }
        if let (Some((_, x)), Some((_, y))) = (&left.result, &right.result) {
            check(q, &[left.difference(&right)], Some((x, y)))?;
            if finished {
                return Ok(());
            }
        } else {
            if finished {
                return Err("missing scalar returns".into());
            }
            continue;
        }
        let frontier = left
            .heads
            .values()
            .chain(right.heads.values())
            .map(|(_, guard)| guard.clone())
            .collect::<Vec<_>>();
        if obligation(q, &frontier, None).is_ok() {
            return Ok(());
        }
    }
    Err("loop induction inconclusive and bounded frontier still reachable or unknown".into())
}

pub(super) fn compare(q: &Query<'_>, a: &Function, b: &Function, env: &Env) -> Result<(), String> {
    let left = Graph::build(&a.body)?;
    let right = Graph::build(&b.body)?;
    if (left.has_heads() || right.has_heads()) && induct(&mut q.clone(), &left, &right, env).is_ok()
    {
        return Ok(());
    }
    bounded(&mut q.clone(), &left, &right, env)
}
