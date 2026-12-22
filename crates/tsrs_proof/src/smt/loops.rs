//! Coinduction at matching scalar loop heads. The bounded pass is only
//! used for reachable differences or loops whose frontier is proved empty.
use super::{Env, Function, Path, Query, Stmt, Transfers, Type, solve};
use std::fmt::Write as _;

struct Loop<'a> {
    prefix: &'a [Stmt],
    test: &'a super::BoolExpr,
    body: &'a [Stmt],
    tail: &'a [Stmt],
}
fn fragment(body: &[Stmt]) -> bool {
    body.iter().all(|s| match s {
        Stmt::If { then_branch, else_branch, .. } => fragment(then_branch) && fragment(else_branch),
        Stmt::Block(b) => fragment(b),
        Stmt::Assign { .. }
        | Stmt::Let { .. }
        | Stmt::Continue
        | Stmt::Break
        | Stmt::Jump { depth: 0, .. }
        | Stmt::Return(Some(_), _) => true,
        _ => false,
    })
}
fn split(f: &Function) -> Result<Option<Loop<'_>>, String> {
    let Some(i) = f.body.iter().position(|s| matches!(s, Stmt::While { .. })) else {
        return if super::analysis::pure(&f.body) {
            Ok(None)
        } else {
            Err("unsupported control flow".into())
        };
    };
    let Stmt::While { cond, body, first_var: None, .. } = &f.body[i] else {
        return Err("unsupported loop head".into());
    };
    let prefix = &f.body[..i];
    let tail = &f.body[i + 1..];
    if !prefix.iter().all(|s| matches!(s, Stmt::Let { .. } | Stmt::Assign { .. }))
        || !fragment(body)
        || !super::analysis::pure(tail)
    {
        return Err("expected one top-level scalar loop and a pure suffix".into());
    }
    Ok(Some(Loop { prefix, test: cond, body, tail }))
}

fn check(q: &Query<'_>, bad: &[String]) -> Result<(), String> {
    if !q.failures.is_empty() || bad.is_empty() {
        return Err("unsupported loop side conditions".into());
    }
    let mut script = q.script.clone();
    let _ = writeln!(script, "(assert (or {}))\n{}", bad.join(" "), q.check_command());
    if script.len() > 2_000_000 {
        return Err("loop comparison budget exceeded".into());
    }
    let mut warnings = vec![];
    solve(&script, &mut warnings)?;
    warnings.first().map_or(Ok(()), |w| Err(w.clone()))
}
fn different(a: &[(String, String)], b: &[(String, String)]) -> Result<Vec<String>, String> {
    if a.len().saturating_mul(b.len()) > 4096 {
        return Err("too many paired exits".into());
    }
    let mut bad = vec!["false".to_owned()];
    for (g, x) in a {
        for (h, y) in b {
            bad.push(format!("(and {g} {h} (distinct {x} {y}))"));
        }
    }
    Ok(bad)
}
fn step(
    q: &mut Query<'_>,
    l: &Loop<'_>,
    state: Env,
    guard: &str,
) -> Result<(Vec<Path>, Vec<Path>), String> {
    let test = q.boolean(l.test, &state)?;
    let enter = q.define(Type::Boolean, Some(&format!("(and {guard} {test})")))?;
    let exit = q.define(Type::Boolean, Some(&format!("(and {guard} (not {test}))")))?;
    q.loops.push(Transfers::default());
    let mut next = q.execute(l.body, vec![(state.clone(), enter)])?;
    let Transfers { mut exits, back_edges } = q.loops.pop().ok_or("lost loop frame")?;
    next.extend(back_edges);
    for (env, _) in next.iter_mut().chain(&mut exits) {
        env.retain(|k, _| state.contains_key(k));
    }
    exits.push((state, exit));
    Ok((next, exits))
}
fn finish(q: &mut Query<'_>, tail: &[Stmt], paths: Vec<Path>) -> Result<(), String> {
    if !q.execute(tail, paths)?.is_empty() {
        return Err("loop suffix falls through".into());
    }
    Ok(())
}
fn bounded(
    q: &mut Query<'_>,
    f: &Function,
    l: Option<&Loop<'_>>,
    env: &Env,
    depth: usize,
) -> Result<Vec<String>, String> {
    let Some(l) = l else {
        finish(q, &f.body, vec![(env.clone(), "true".into())])?;
        return Ok(vec![]);
    };
    let mut states = q.execute(l.prefix, vec![(env.clone(), "true".into())])?;
    for _ in 0..depth {
        let mut following = vec![];
        for (s, g) in states {
            let (next, exits) = step(q, l, s, &g)?;
            finish(q, l.tail, exits)?;
            following.extend(next);
            if following.len() > 64 {
                return Err("loop frontier too large".into());
            }
        }
        states = following;
    }
    Ok(states.into_iter().map(|(_, g)| g).collect())
}
fn equal_state(a: &Env, b: &Env) -> Result<String, String> {
    if !a.keys().eq(b.keys()) {
        return Err("loop bindings differ".into());
    }
    let mut eq = String::from("(and true");
    for (name, (ty, x)) in a {
        let (other, y) = &b[name];
        if ty != other {
            return Err("loop sorts differ".into());
        }
        let _ = write!(eq, " (= {x} {y})");
    }
    eq.push(')');
    Ok(eq)
}
fn induct(q: &mut Query<'_>, a: &Loop<'_>, b: &Loop<'_>, env: &Env) -> Result<(), String> {
    let mut init = |l: &Loop<'_>| {
        q.execute(l.prefix, vec![(env.clone(), "true".into())])?
            .pop()
            .map(|s| s.0)
            .ok_or_else(|| "missing head".to_owned())
    };
    let mut head = init(a)?;
    let other = init(b)?;
    let mut bad = vec![format!("(not {})", equal_state(&head, &other)?)];
    // The induction state is arbitrary. No user invariant is assumed.
    for (ty, sym) in head.values_mut() {
        *sym = q.define(*ty, None)?;
    }
    let mut transfer = |l: &Loop<'_>| -> Result<_, String> {
        let (next, exits) = step(q, l, head.clone(), "true")?;
        finish(q, l.tail, exits)?;
        Ok((next, std::mem::take(&mut q.returns)))
    };
    let (left, x) = transfer(a)?;
    let (right, y) = transfer(b)?;
    bad.extend(different(&x, &y)?);
    for (back, returns) in [(&left, &y), (&right, &x)] {
        for (_, g) in back {
            for (h, _) in returns {
                bad.push(format!("(and {g} {h})"));
            }
        }
    }
    for (s, g) in &left {
        for (t, h) in &right {
            bad.push(format!("(and {g} {h} (not {}))", equal_state(s, t)?));
        }
    }
    check(q, &bad)
}
pub(super) fn compare(q: &Query<'_>, a: &Function, b: &Function, env: &Env) -> Result<(), String> {
    let (l, r) = (split(a)?, split(b)?);
    if let (Some(x), Some(y)) = (&l, &r) {
        let mut trial = q.clone();
        if induct(&mut trial, x, y, env).is_ok() {
            return Ok(());
        }
    }
    for depth in [1, 2, 5] {
        let mut trial = q.clone();
        let mut frontier = bounded(&mut trial, a, l.as_ref(), env, depth)?;
        let left = std::mem::take(&mut trial.returns);
        frontier.extend(bounded(&mut trial, b, r.as_ref(), env, depth)?);
        let right = std::mem::take(&mut trial.returns);
        check(&trial, &different(&left, &right)?)?;
        if frontier.is_empty() || check(&trial, &frontier).is_ok() {
            return Ok(());
        }
    }
    Err("loop induction inconclusive and bounded frontier still reachable or unknown".into())
}
