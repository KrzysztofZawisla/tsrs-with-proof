//! Product execution with shared inputs and disjoint SSA names.
use super::{
    Arithmetic, BoolExpr, Env, Expr, Function, FunctionStatus, NumExpr, Stmt, Type, query_for,
    relation, solve, watch,
};
use crate::ir::Program;
use crate::vc::{Mode, verify_function};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

pub(super) fn pure(body: &[Stmt]) -> bool {
    body.iter().all(|s| match s {
        Stmt::If { then_branch, else_branch, .. } => pure(then_branch) && pure(else_branch),
        Stmt::Block(b) => pure(b),
        Stmt::Let { .. } | Stmt::Assign { .. } | Stmt::Return(Some(_), _) => true,
        _ => false,
    })
}

fn scalar(f: &Function) -> bool {
    !f.trusted
        && !f.heap
        && f.arithmetic != Arithmetic::Collections
        && matches!(f.return_type, Type::Number | Type::Boolean)
        && f.params
            .iter()
            .all(|p| p.default.is_none() && matches!(p.ty, Type::Number | Type::Boolean))
}

// Closed reactions have already been scheduled by the protocol lowerer.
// Only consume its scalar, side-effect-free suspension markers.
fn checkpoints(f: &Function) -> (Function, usize) {
    let mut copy = f.clone();
    copy.body.retain(|stmt| {
        let Stmt::Expr(Expr::Await(value)) = stmt else {
            return true;
        };
        !matches!(
            **value,
            Expr::Num(NumExpr::Const(_)) | Expr::Bool(BoolExpr::True | BoolExpr::False)
        )
    });
    let count = f.body.len() - copy.body.len();
    (copy, count)
}
pub(super) fn compare(a: &Function, b: &Function, arithmetic: Arithmetic) -> Result<(), String> {
    if a.heap || b.heap {
        return super::local_heap::compare(a, b, arithmetic);
    }
    if a.arithmetic == Arithmetic::Collections || b.arithmetic == Arithmetic::Collections {
        return super::heap_product::compare(a, b);
    }
    if a.is_async != b.is_async
        || !scalar(a)
        || !scalar(b)
        || a.params != b.params
        || a.return_type != b.return_type
        || a.requires != b.requires
    {
        return Err(
            "expected two compatible scalars with matching parameters and preconditions".into()
        );
    }
    let (left, right);
    let (a, b) = if a.is_async {
        left = checkpoints(a);
        right = checkpoints(b);
        if left.1 != right.1 {
            return Err("different async checkpoint counts".into());
        }
        (&left.0, &right.0)
    } else {
        (a, b)
    };
    let mut spec = a.clone();
    spec.arithmetic = arithmetic;
    spec.ensures.clear();
    let (mut q, _) = query_for(&spec);
    let mut env = Env::new();
    for p in &a.params {
        let symbol = q.define(p.ty, None)?;
        watch(&mut q.script, &p.name, &symbol);
        env.insert(p.name.clone(), (p.ty, symbol.clone()));
        env.insert(format!("old({})", p.name), (p.ty, symbol));
    }
    for pre in &a.requires {
        let term = q.boolean(pre, &env)?;
        let _ = writeln!(q.script, "(assert {term})");
    }
    if !a.requires.is_empty() {
        q.script.push_str(";@entry true\n");
    }
    if !pure(&a.body) || !pure(&b.body) {
        return super::loops::compare(&q, a, b, &env);
    }
    let mut run = |f: &Function| -> Result<String, String> {
        if !q.execute(&f.body, vec![(env.clone(), "true".into())])?.is_empty()
            || q.returns.is_empty()
            || !q.failures.is_empty()
        {
            return Err("expected a scalar return on every path".into());
        }
        let mut exits = std::mem::take(&mut q.returns);
        let (_, mut value) = exits.pop().expect("checked nonempty exits");
        // The guards partition the input domain because neither side can assume,
        // loop, throw or fall through. The last exit is the default.
        for (guard, v) in exits {
            value = q.define(f.return_type, Some(&format!("(ite {guard} {v} {value})")))?;
        }
        Ok(value)
    };
    let left = run(a)?;
    let right = run(b)?;
    q.script = q
        .script
        .lines()
        .filter(|line| !line.starts_with(";@watch result "))
        .map(|s| format!("{s}\n"))
        .collect::<Vec<_>>()
        .concat();
    watch(&mut q.script, "before", &left);
    watch(&mut q.script, "after", &right);
    // SMT structural equality on FP implements JS SameValue (+0 != -0, NaN == NaN).
    let check = q.check_command();
    let _ = write!(q.script, "(assert (not (= {left} {right})))\n{check}");
    let mut warnings = Vec::new();
    solve(&q.script, &mut warnings)?;
    warnings.first().map_or(Ok(()), |e| Err(e.clone()))
}

pub fn compare_programs(a: &Program, b: &Program) -> Result<Vec<String>, String> {
    if a.functions.is_empty() || a.functions.len() != b.functions.len() {
        return Err("function sets differ or are empty".into());
    }
    let mut names = vec![];
    for f in &a.functions {
        let g = b
            .functions
            .iter()
            .find(|g| f.name == g.name && f.exported == g.exported && f.default == g.default)
            .ok_or_else(|| format!("unmatched function {}", f.name))?;
        compare(f, g, Arithmetic::Ieee754).map_err(|e| format!("{}: {e}", f.name))?;
        names.push(f.name.clone());
    }
    Ok(names)
}

pub fn mutation_result(f: &Function, mutant: &Function, p: &Program, m: Mode) -> String {
    let report = verify_function(mutant, p, m);
    if report.status == FunctionStatus::Verified && crate::quality::feasible(&report) {
        match compare(f, mutant, f.arithmetic) {
            Ok(()) => "equivalent".into(),
            Err(e) if e.starts_with("Z3 found a counterexample") => format!("survived: {e}"),
            Err(e) => format!("inconclusive: {e}"),
        }
    } else if report.errors.iter().any(|e| e.starts_with("Z3 found a counterexample")) {
        "rejected".into()
    } else {
        "not proved".into()
    }
}

pub fn strength(f: &Function, p: &Program, m: Mode) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    if !scalar(f) || f.ensures.is_empty() {
        out.insert("analysis".into(), "unsupported".into());
        return out;
    }
    let mut variants = if f.return_type == Type::Number {
        vec![
            ("0".to_owned(), Expr::Num(NumExpr::Const(0))),
            ("1".into(), Expr::Num(NumExpr::Const(1))),
            ("-1".into(), Expr::Num(NumExpr::Const(-1))),
        ]
    } else {
        vec![
            ("true".into(), Expr::Bool(BoolExpr::True)),
            ("false".into(), Expr::Bool(BoolExpr::False)),
        ]
    };
    for param in f.params.iter().filter(|x| x.ty == f.return_type).take(4) {
        variants.push((param.name.clone(), Expr::Var(param.name.clone())));
        if param.ty == Type::Number {
            let x = Box::new(NumExpr::Var(param.name.clone()));
            variants.push((format!("-{}", param.name), Expr::Num(NumExpr::Neg(x.clone()))));
            variants.push((
                format!("{} * {}", param.name, param.name),
                Expr::Num(NumExpr::Mul(x.clone(), x)),
            ));
        }
    }
    for (label, expr) in variants {
        let mut mutant = f.clone();
        mutant.body = vec![Stmt::Return(Some(expr), f.span)];
        out.insert(format!("return {label}"), mutation_result(f, &mutant, p, m));
    }
    out
}

// Mine bounds and offsets from the implementation, then check every candidate
// in isolation. No candidate can justify a sibling or a recursive call.
fn constants(body: &[Stmt], values: &mut BTreeSet<i128>) {
    fn number(n: &NumExpr, v: &mut BTreeSet<i128>) {
        match n {
            NumExpr::Const(c) => {
                v.insert(*c);
            }
            NumExpr::Add(x, y) | NumExpr::Sub(x, y) | NumExpr::Mul(x, y) => {
                number(x, v);
                number(y, v);
            }
            NumExpr::Ite { then_value, else_value, .. } => {
                number(then_value, v);
                number(else_value, v);
            }
            _ => {}
        }
    }
    for s in body {
        match s {
            Stmt::Return(Some(Expr::Num(n)), _)
            | Stmt::Assign { value: Expr::Num(n), .. }
            | Stmt::Let { value: Expr::Num(n), .. } => number(n, values),
            Stmt::If { then_branch, else_branch, .. } => {
                constants(then_branch, values);
                constants(else_branch, values);
            }
            Stmt::While { body, .. } | Stmt::Block(body) => constants(body, values),
            _ => {}
        }
    }
}
pub fn suggest(f: &Function, p: &Program, m: Mode) -> Vec<String> {
    if f.arithmetic == Arithmetic::Collections
        || f.heap
        || f.is_async
        || !crate::vc::collect_calls(&f.body).is_empty()
    {
        return vec![];
    }
    let mut base = f.clone();
    base.verified = true;
    base.ensures.clear();
    base.ensures_spans.clear();
    if base.arithmetic != Arithmetic::Kernel {
        if f.ensures.is_empty() {
            return vec![];
        }
        return super::verify(&base)
            .warnings
            .into_iter()
            .filter(|s| s.starts_with("inferred and checked"))
            .collect();
    }
    let loop_hints = loop_facts(&mut base, p, m);
    let mut candidates = BTreeMap::new();
    if let Some((text, goal)) = relation::derive(&base) {
        candidates.insert(text, goal);
    }
    let mut propose = |text: String| {
        if let Ok(g) = crate::contracts::parse_formula(&text) {
            candidates.insert(text, g);
        }
    };
    if f.return_type == Type::Number {
        let mut bounds = BTreeSet::from([0, 1]);
        constants(&f.body, &mut bounds);
        for c in bounds.into_iter().take(12) {
            for op in ["==", ">=", "<="] {
                propose(format!("result {op} {c}"));
            }
            for x in f.params.iter().filter(|x| x.ty == Type::Number).take(4) {
                for sign in ["+", "-"] {
                    if c != 0 {
                        propose(format!("result == old({}) {sign} {c}", x.name));
                    }
                }
                if c == 0 {
                    for op in ["==", ">=", "<="] {
                        propose(format!("result {op} old({})", x.name));
                    }
                }
            }
        }
    }
    let mut seen = f.ensures.clone();
    loop_hints
        .into_iter()
        .chain(candidates.into_iter().filter_map(|(label, goal)| {
            if seen.contains(&goal) {
                return None;
            }
            seen.push(goal.clone());
            base.ensures = vec![goal];
            base.ensures_spans = vec![base.span];
            let report = verify_function(&base, p, m);
            (report.status == FunctionStatus::Verified
                && crate::quality::feasible(&report)
                && !report.obligations.is_empty()
                && report.axioms.is_empty())
            .then(|| format!("inferred and checked @ensures {label}"))
        }))
        .collect()
}

// Houdini elimination for a single top-level kernel loop. Synthetic line
// numbers associate every failed initiation/preservation VC with its candidate.
// No synthetic spans escape the scratch copy.
fn loop_facts(base: &mut Function, p: &Program, m: Mode) -> Vec<String> {
    use crate::ir::{CmpOp, SourceSpan};
    let mut loops = base.body.iter().enumerate().filter(|(_, s)| matches!(s, Stmt::While { .. }));
    let Some((
        index,
        Stmt::While { body, cond, span, first_var: None, invariant_clauses, decreases, .. },
    )) = loops.next()
    else {
        return vec![];
    };
    if loops.next().is_some()
        || !invariant_clauses.is_empty()
        || !pure(body)
        || !pure(&base.body[..index])
    {
        return vec![];
    }
    let line = span.line;
    let mut inputs = base
        .params
        .iter()
        .filter(|x| x.ty == Type::Number)
        .map(|p| p.name.clone())
        .collect::<BTreeSet<_>>();
    for s in &base.body[..index] {
        if let Stmt::Let { name, ty, value } = s
            && (*ty == Some(Type::Number)
                || matches!(value, Expr::Num(_))
                || matches!(value,Expr::Var(id) if inputs.contains(id)))
        {
            inputs.insert(name.clone());
        }
    }
    let assigned = crate::vc::assigned_vars(body);
    let mut pool = vec![];
    for x in inputs.intersection(&assigned).take(4) {
        for cmp in [">=", "<="] {
            pool.push(format!("{x} {cmp} 0"));
            for y in inputs.iter().take(4) {
                if x != y {
                    pool.push(format!("{x} {cmp} {y}"));
                }
            }
        }
    }
    let mut facts = pool
        .into_iter()
        .filter_map(|s| Some((crate::contracts::parse_formula(&s).ok()?, s)))
        .collect::<Vec<_>>();
    let mut trial = base.clone();
    let mut rank = None;
    if decreases.is_none()
        && let BoolExpr::Compare(op, l, r) = cond
    {
        let term = |n: &NumExpr| match n {
            NumExpr::Var(x) => Some(x.clone()),
            NumExpr::Const(k) => Some(k.to_string()),
            _ => None,
        };
        if let (Some(a), Some(b)) = (term(l), term(r)) {
            rank = match op {
                CmpOp::Lt | CmpOp::Le => {
                    Some((NumExpr::Sub(r.clone(), l.clone()), format!("{b} - {a}")))
                }
                CmpOp::Gt | CmpOp::Ge => {
                    Some((NumExpr::Sub(l.clone(), r.clone()), format!("{a} - {b}")))
                }
                _ => None,
            };
        }
    }
    loop {
        let Stmt::While { invariant_clauses, .. } = &mut trial.body[index] else { unreachable!() };
        *invariant_clauses = facts
            .iter()
            .zip(1_u32..)
            .map(|((g, _), id)| (g.clone(), SourceSpan { line: id, ..SourceSpan::default() }))
            .collect();
        let report = verify_function(&trial, p, m);
        if report.status == FunctionStatus::Verified
            && report.axioms.is_empty()
            && crate::quality::feasible(&report)
            && report.obligations.iter().any(|o| o.name == "loop-entry")
        {
            let mut out = facts
                .iter()
                .map(|(_, s)| format!("inferred and checked @invariant {s} (line {line})"))
                .collect::<Vec<_>>();
            if let Some((measure, label)) = rank {
                // A step can cross the guard. Try one unit of slack, but only
                // report it if entry and every back edge stay nonnegative.
                for (value, text) in [
                    (measure.clone(), label.clone()),
                    (
                        NumExpr::Add(Box::new(measure), Box::new(NumExpr::Const(1))),
                        format!("{label} + 1"),
                    ),
                ] {
                    let mut candidate = trial.clone();
                    if let Stmt::While { decreases, .. } = &mut candidate.body[index] {
                        *decreases = Some(Box::new(value));
                    }
                    let measured = verify_function(&candidate, p, m);
                    if measured.status == FunctionStatus::Verified
                        && measured.obligations.iter().any(|o| o.name == "loop-decreases")
                    {
                        out.push(format!("inferred and checked @decreases {text} (line {line})"));
                        trial = candidate;
                        break;
                    }
                }
            }
            *base = trial;
            return out;
        }
        let failed = report
            .obligations
            .iter()
            .filter(|o| !o.proved && matches!(o.name.as_str(), "loop-entry" | "loop-invariant"))
            .map(|o| o.line)
            .collect::<BTreeSet<_>>();
        let count = facts.len();
        facts = facts
            .into_iter()
            .zip(1_u32..)
            .filter_map(|(x, id)| (!failed.contains(&id)).then_some(x))
            .collect();
        if facts.len() == count {
            return vec![];
        }
    }
}
