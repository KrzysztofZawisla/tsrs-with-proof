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
    let calls = crate::vc::collect_calls(&f.body);
    let recursive = calls.contains(&f.name);
    if f.arithmetic == Arithmetic::Collections
        || f.is_async
        || calls.iter().any(|id| id != &f.name)
        || (recursive && f.decreases.is_none())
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
    let mut loop_hints = if recursive || f.heap { vec![] } else { loop_facts(&mut base, p, m) };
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
    if f.return_type == Type::Boolean {
        propose("result".into());
        propose("!result".into());
        for v in f.params.iter().filter(|v| v.ty == Type::Boolean) {
            propose(format!("result <=> old({})", v.name));
            propose(format!("result <=> !old({})", v.name));
        }
    }
    // Reduce a supplied sufficient precondition by deletion, checking the
    // original guarantees together after each removal.
    if !recursive && !f.requires.is_empty() && !f.ensures.is_empty() {
        let mut trial = f.clone();
        let mut removed = vec![];
        for i in (0..f.requires.len()).rev() {
            let mut weaker = trial.clone();
            weaker.requires.remove(i);
            if i < weaker.requires_spans.len() {
                weaker.requires_spans.remove(i);
            }
            let report = verify_function(&weaker, p, m);
            if report.status == FunctionStatus::Verified
                && report.axioms.is_empty()
                && crate::quality::feasible(&report)
                && !report.obligations.is_empty()
            {
                removed.push((i + 1).to_string());
                trial = weaker;
            }
        }
        if !removed.is_empty() {
            loop_hints.push(format!(
                "inferred and checked sufficient domain after removing @requires clauses {}",
                removed.join(", ")
            ));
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
            // Recursive hypotheses must use the candidate itself, with
            // decreasing calls checked against the same implementation.
            let report = if recursive {
                let mut trial = p.clone();
                *trial.functions.iter_mut().find(|g| g.name == base.name)? = base.clone();
                let result = crate::vc::verify_program(&trial, m);
                if result.has_failures() {
                    return None;
                }
                result.functions.into_iter().find(|g| g.name == base.name)?
            } else {
                verify_function(&base, p, m)
            };
            (report.status == FunctionStatus::Verified
                && crate::quality::feasible(&report)
                && !report.obligations.is_empty()
                && report.axioms.is_empty())
            .then(|| format!("inferred and checked @ensures {label}"))
        }))
        .collect()
}

fn visit_loops(
    body: &mut [Stmt],
    mut inputs: BTreeSet<String>,
    visit: &mut impl FnMut(&mut Stmt, &BTreeSet<String>),
) {
    for s in body {
        if matches!(s, Stmt::While { first_var: None, .. }) {
            visit(s, &inputs);
        }
        match s {
            Stmt::Let { name, ty, value }
                if *ty == Some(Type::Number)
                    || matches!(value, Expr::Num(_))
                    || matches!(&*value,Expr::Var(id) if inputs.contains(id)) =>
            {
                inputs.insert(name.clone());
            }
            Stmt::While { body, .. } | Stmt::Block(body) => {
                visit_loops(body, inputs.clone(), visit);
            }
            Stmt::If { then_branch, else_branch, .. } => {
                visit_loops(then_branch, inputs.clone(), visit);
                visit_loops(else_branch, inputs.clone(), visit);
            }
            _ => {}
        }
    }
}

// Eliminate failed candidates at all nested loop heads together. Each
// surviving conjunction is checked from function entry before use.
fn loop_facts(base: &mut Function, p: &Program, m: Mode) -> Vec<String> {
    use crate::ir::{CmpOp, SourceSpan};
    let inputs = base
        .params
        .iter()
        .filter(|p| p.ty == Type::Number)
        .map(|p| p.name.clone())
        .collect::<BTreeSet<_>>();
    let mut trial = base.clone();
    let mut labels = BTreeMap::new();
    let mut ranks = vec![];
    let mut serial = u32::MAX;
    visit_loops(&mut trial.body, inputs.clone(), &mut |stmt, inputs| {
        let Stmt::While { body, cond, span, invariant_clauses, decreases, .. } = stmt else {
            return;
        };
        if invariant_clauses.is_empty() {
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
            let facts = pool
                .into_iter()
                .filter_map(|s| Some((crate::contracts::parse_formula(&s).ok()?, s)))
                .collect::<Vec<_>>();

            for (g, label) in facts {
                serial -= 1;
                labels.insert(
                    serial,
                    format!("inferred and checked @invariant {label} (line {})", span.line),
                );
                invariant_clauses.push((g, SourceSpan { line: serial, ..*span }));
            }
        }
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

        if let Some((measure, label)) = rank {
            ranks.push((*span, measure, label));
        }
    });
    if labels.is_empty() && ranks.is_empty() {
        return vec![];
    }
    let mut out = loop {
        let report = verify_function(&trial, p, m);
        if report.status == FunctionStatus::Verified
            && report.axioms.is_empty()
            && crate::quality::feasible(&report)
        {
            break report
                .obligations
                .iter()
                .filter(|o| o.name == "loop-entry")
                .filter_map(|o| labels.get(&o.line).cloned())
                .collect::<Vec<_>>();
        }
        let failed = report
            .obligations
            .iter()
            .filter(|o| !o.proved && labels.contains_key(&o.line))
            .map(|o| o.line)
            .collect::<BTreeSet<_>>();
        if failed.is_empty() {
            return vec![];
        }
        labels.retain(|line, _| !failed.contains(line));
        visit_loops(&mut trial.body, inputs.clone(), &mut |s, _| {
            if let Stmt::While { invariant_clauses, .. } = s {
                invariant_clauses.retain(|(_, span)| !failed.contains(&span.line));
            }
        });
    };
    for (site, measure, label) in ranks {
        for (value, text) in [
            (measure.clone(), label.clone()),
            (NumExpr::Add(Box::new(measure), Box::new(NumExpr::Const(1))), format!("{label} + 1")),
        ] {
            let mut candidate = trial.clone();
            visit_loops(&mut candidate.body, inputs.clone(), &mut |s, _| {
                if let Stmt::While { span, decreases, .. } = s
                    && *span == site
                {
                    *decreases = Some(Box::new(value.clone()));
                }
            });
            let report = verify_function(&candidate, p, m);
            if report.status == FunctionStatus::Verified
                && report.axioms.is_empty()
                && crate::quality::feasible(&report)
                && report.obligations.iter().any(|o| o.name == "loop-decreases" && o.span == site)
            {
                out.push(format!("inferred and checked @decreases {text} (line {})", site.line));
                trial = candidate;
                break;
            }
        }
    }
    *base = trial;
    out
}
