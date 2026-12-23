//! Relational induction over a shared sequence of recurring event sources.
//! Each side has already proved its own invariant, safety and (for
//! untilSettled) progress. A failing inductive step is not a reachable
//! counterexample. Search actual prefixes separately for counterexamples.
use super::heap_product::{Observation, SELECTORS, Side, mismatch, rename_with_prefix, side};
use super::{Function, solve, watch};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

const RECURRING: &str = ";@abstract recurring";
const DIFFERENT_CELLS: &str = "recurring capture counts differ";
const MAX_PRODUCT_BYTES: usize = 4_000_000;

pub(super) fn applies(f: &Function) -> bool {
    f.collection_query
        .as_deref()
        .is_some_and(|queries| queries.iter().any(|q| q.lines().any(|l| l == RECURRING)))
}

struct Point {
    state: Observation,
    cells: BTreeMap<String, String>,
}

impl Point {
    fn guard(&self) -> &str {
        &self.state[1]
    }

    fn same_cells(&self, other: &Self) -> Result<String, String> {
        if self.cells.len() != other.cells.len() {
            return Err(DIFFERENT_CELLS.into());
        }
        // A renaming of a local does not change its semantics. Sorted names
        // select one candidate bijection, checked at entry and every step.
        let mut same = String::from("(and true");
        for (x, y) in self.cells.values().zip(other.cells.values()) {
            let _ = write!(same, " (= {x} {y})");
        }
        same.push(')');
        Ok(same)
    }

    // Incoming order is unobservable except through the relative order of
    // live keys. Equal orders admit one common reindexing at a fresh head.
    // Compare actual successor orders extensionally in difference() below.
    fn aligned(&self, other: &Self) -> Result<String, String> {
        let mut same = format!("(and {}", self.same_cells(other)?);
        for (x, y) in self.state[2..].iter().zip(&other.state[2..]) {
            let _ = write!(same, " (= {x} {y})");
        }
        same.push(')');
        Ok(same)
    }

    fn difference(&self, other: &Self) -> Result<String, String> {
        if self.state[0] == "throw" || other.state[0] == "throw" {
            return Ok(mismatch(&self.state, &other.state));
        }
        Ok(format!(
            "(or {} (not {}))",
            mismatch(&self.state, &other.state),
            self.same_cells(other)?
        ))
    }
}

struct Phase {
    base: Point,
    head: Point,
    steps: BTreeMap<String, Vec<Point>>,
}

struct Trace {
    phases: Vec<Phase>,
    exits: Vec<Observation>,
}

fn trace(
    script: &mut String,
    side: &Side<'_>,
    shared: usize,
    prefix: &str,
) -> Result<Trace, String> {
    let code = &side.code[shared..];
    let names = code
        .iter()
        .filter_map(|line| {
            line.strip_prefix("(define-fun ")
                .or_else(|| line.strip_prefix("(declare-const "))?
                .split_whitespace()
                .next()
        })
        .collect::<BTreeSet<_>>();
    let rename = |s: &str| rename_with_prefix(s, &names, prefix);
    let mut exits = side.exits.clone();
    for obs in &mut exits {
        for term in &mut obs[1..] {
            *term = rename(term);
        }
    }
    let mut phases = Vec::<Phase>::new();
    let mut base = None;
    let mut havoc = false;
    for &line in code {
        match line {
            RECURRING => {}
            ";@head-start" => havoc = true,
            ";@head-end" => havoc = false,
            _ if line.starts_with("(define-fun ")
                || havoc
                    && (line.starts_with("(declare-const ") || line.starts_with("(assert ")) =>
            {
                let _ = writeln!(script, "{}", rename(line));
            }
            _ => {
                let json = line
                    .strip_prefix(";@event ")
                    .ok_or("unsupported choice, effect or allocation across recurring schedules")?;
                let (source, mut state, mut cells): (
                    Option<String>,
                    Observation,
                    BTreeMap<String, String>,
                ) = serde_json::from_str(json).map_err(|e| e.to_string())?;
                for term in state[1..].iter_mut().chain(cells.values_mut()) {
                    *term = rename(term);
                }
                let point = Point { state, cells };
                match (point.state[0].as_str(), source) {
                    ("run" | "untilSettled", None) => base = Some(point),
                    ("head", None) => phases.push(Phase {
                        base: base.take().ok_or("missing recurring entry")?,
                        head: point,
                        steps: BTreeMap::new(),
                    }),
                    ("step" | "throw", Some(source)) => {
                        if point.state[0] == "throw" {
                            // The ordinary observer also emits all uncaught
                            // throws at function exit. Remove exactly the one
                            // belonging to this step from the stop frontier.
                            let i = exits
                                .iter()
                                .position(|o| *o == point.state)
                                .ok_or("missing recurring exception")?;
                            exits.swap_remove(i);
                        }
                        phases
                            .last_mut()
                            .ok_or("missing recurring head")?
                            .steps
                            .entry(source)
                            .or_default()
                            .push(point);
                    }
                    _ => return Err("invalid recurring observation".into()),
                }
            }
        }
    }
    if phases.is_empty()
        || exits.is_empty()
        || phases.iter().any(|phase| phase.steps.is_empty())
        || base.is_some()
    {
        return Err("incomplete recurring event observations".into());
    }
    Ok(Trace { phases, exits })
}

fn missing<'a>(guards: impl Iterator<Item = &'a str>) -> String {
    format!("(not (or {}))", guards.collect::<Vec<_>>().join(" "))
}

// Project only the two observations that actually witness the difference.
// The terms are declared in the bounded query, never in the proof.
fn witness_pair(x: &Observation, y: &Observation) -> String {
    format!(
        "(and {} (= beforeThrow (bit {})) (= afterThrow (bit {})) (= beforeValue {}) (= afterValue {}) (= beforeCell (select (select {} diffAddr) diffKey)) (= afterCell (select (select {} diffAddr) diffKey)))",
        mismatch(x, y),
        x[0] == "throw",
        y[0] == "throw",
        x[2],
        y[2],
        x[3],
        y[3]
    )
}

fn source_tag(source: &str, choice: &str) -> String {
    let mut tag = String::new();
    for u in source.encode_utf16() {
        let _ = write!(tag, "{u:04x}");
    }
    format!("(= {choice} (txt \"{tag}\"))")
}

fn exits(script: &mut String, name: &str, a: &Trace, b: &Trace, coverage: bool) {
    let _ = write!(script, "(define-fun {name} () Bool (or");
    if coverage {
        for t in [a, b] {
            let gap = missing(t.exits.iter().map(|o| o[1].as_str()));
            let _ = write!(script, " {gap}");
        }
    }
    for x in &a.exits {
        for y in &b.exits {
            let diff = if coverage { mismatch(x, y) } else { witness_pair(x, y) };
            let _ = write!(script, " (and {} {} {diff})", x[1], y[1]);
        }
    }
    script.push_str("))\n");
}

const CHECK: &str = "(check-sat-using (then simplify solve-eqs elim-term-ite simplify smt))";

// Z3 can decide reachability but fail to convert its array model. Pin one
// source at a time in the same path formula, keeping all earlier choices.
// This yields a jointly feasible prefix without guessing any heap cells.
fn project_sources(assertions: &str, trace: &Trace, turn: usize) -> Option<String> {
    let sources = trace.phases[0].steps.keys().collect::<Vec<_>>();
    let mut fixed = assertions.to_owned();
    let mut prefix = vec![];
    for index in 0..=turn {
        let choice = format!("eventSource{index}");
        let mut options = sources
            .iter()
            .map(|name| (source_tag(name, &choice), format!("{name:?}")))
            .collect::<Vec<_>>();
        if index == turn && trace.phases[0].base.state[0] == "run" {
            options.push((format!("(= {choice} undef)"), "undefined".to_owned()));
        }
        let mut probe = fixed.clone();
        for (predicate, _) in &options {
            let _ = writeln!(probe, "(push)\n(assert {predicate})\n{CHECK}\n(pop)");
        }
        if probe.len() > MAX_PRODUCT_BYTES {
            return None;
        }
        let answer = super::run_z3(&probe).ok()?;
        let rows = answer.split_whitespace().collect::<Vec<_>>();
        if rows.len() != options.len()
            || rows.iter().any(|&r| !matches!(r, "sat" | "unsat" | "unknown"))
        {
            return None;
        }
        let (predicate, name) = options.get(rows.iter().position(|&r| r == "sat")?)?;
        let _ = writeln!(fixed, "(assert {predicate})");
        prefix.push(format!("event[{index}].source = {name}"));
    }
    Some(prefix.join(", "))
}

fn check(
    mut script: String,
    entry: &str,
    bad: &str,
    replay: Option<(&Trace, usize)>,
) -> Result<(), String> {
    let _ = writeln!(script, "(assert (and {entry} (or {bad})))\n{CHECK}");
    if script.len() > MAX_PRODUCT_BYTES {
        return Err("recurring product too large".into());
    }
    let mut warnings = Vec::new();
    if let Err(e) = solve(&script, &mut warnings) {
        if e == "Z3 found a counterexample"
            && let Some((trace, turn)) = replay
            && let Some(assertions) = script.trim_end().strip_suffix(CHECK)
            && let Some(prefix) = project_sources(assertions, trace, turn)
        {
            return Err(format!("{e} ({prefix})"));
        }
        return Err(e);
    }
    warnings.first().map_or(Ok(()), |w| Err(w.clone()))
}

fn induction(mut script: String, entry: &str, a: &Trace, b: &Trace) -> Result<(), String> {
    let run = a.phases[0].base.state[0] == "run";
    let mut bad = String::new();
    for t in [a, b] {
        let _ = write!(bad, " {}", missing(t.phases.iter().map(|p| p.base.guard())));
    }
    if run {
        exits(&mut script, "stop", a, b, true);
    }
    for l in &a.phases {
        for r in &b.phases {
            compatible(l, r)?;
            let initial = format!("{} {}", l.base.guard(), r.base.guard());
            let _ = write!(bad, " (and {initial} {})", l.base.difference(&r.base)?);
            let _ = write!(
                bad,
                " (and {initial} {} {} {} (or false",
                l.head.guard(),
                r.head.guard(),
                l.head.aligned(&r.head)?
            );
            if run {
                bad.push_str(" stop");
            }
            for (source, left) in &l.steps {
                let right = &r.steps[source];
                for steps in [left, right] {
                    let _ = write!(bad, " {}", missing(steps.iter().map(Point::guard)));
                }
                for x in left {
                    for y in right {
                        let _ =
                            write!(bad, " (and {} {} {})", x.guard(), y.guard(), x.difference(y)?);
                        if bad.len() > MAX_PRODUCT_BYTES {
                            return Err("recurring transition product too large".into());
                        }
                    }
                }
            }
            bad.push_str("))");
        }
    }
    check(script, entry, &bad, None)
}

fn compatible(l: &Phase, r: &Phase) -> Result<(), String> {
    if l.base.state[0] != r.base.state[0] || l.steps.keys().ne(r.steps.keys()) {
        return Err("recurring queue mode or sources differ".into());
    }
    Ok(())
}

// The same source fires on both sides. A transition after a throw or
// settlement would be unreachable. Keep lexical cells private here: only
// the heap, the result, or an exceptional exit can establish a difference.
fn advance(
    script: &mut String,
    previous: &Trace,
    next: &Trace,
    choice: &str,
) -> Result<(), String> {
    for (prev, new) in previous.phases.iter().zip(&next.phases) {
        let _ = write!(
            script,
            "(assert (=> {} (and {} {} (or false",
            prev.base.guard(),
            prev.head.guard(),
            new.head.guard()
        );
        for (source, steps) in &prev.steps {
            let tag = source_tag(source, choice);
            for p in steps {
                if p.state[0] == "throw" {
                    continue;
                }
                let _ = write!(
                    script,
                    " (and {tag} {} (= {} undef) {})",
                    p.guard(),
                    p.state[2],
                    p.aligned(&new.head)?
                );
                if script.len() > MAX_PRODUCT_BYTES {
                    return Err("recurring replay too large".into());
                }
            }
        }
        script.push_str("))))\n");
    }
    Ok(())
}

fn observe_turn(
    script: &str,
    entry: &str,
    a: &Trace,
    b: &Trace,
    turn: usize,
) -> Result<(), String> {
    let choice = &format!("eventSource{turn}");
    let mut query = script.to_owned();
    let run = a.phases[0].base.state[0] == "run";
    if run {
        exits(&mut query, "stop", a, b, false);
    }
    let mut bad = String::from("false");
    for l in &a.phases {
        for r in &b.phases {
            compatible(l, r)?;
            let _ = write!(
                bad,
                " (and {} {} {} {} (or false",
                l.base.guard(),
                r.base.guard(),
                l.head.guard(),
                r.head.guard()
            );
            if run {
                let _ = write!(bad, " (and (= {choice} undef) stop)");
            }
            for (source, left) in &l.steps {
                let _ = write!(bad, " (and {} (or false", source_tag(source, choice));
                for x in left {
                    for y in &r.steps[source] {
                        let _ = write!(
                            bad,
                            " (and {} {} {})",
                            x.guard(),
                            y.guard(),
                            witness_pair(&x.state, &y.state)
                        );
                        if bad.len() > MAX_PRODUCT_BYTES {
                            return Err("recurring replay too large".into());
                        }
                    }
                }
                bad.push_str("))");
            }
            bad.push_str("))");
        }
    }
    check(query, entry, &bad, Some((a, turn)))
}

fn replay(
    mut script: String,
    left: &Side<'_>,
    right: &Side<'_>,
    shared: usize,
    mut l: Trace,
    mut r: Trace,
) -> Result<(), String> {
    for line in &left.watches {
        let _ = writeln!(script, "{line}");
    }
    watch(&mut script, "heap.address", "diffAddr");
    watch(&mut script, "heap.key", "diffKey");
    for (label, name) in [
        ("before.throw", "beforeThrow"),
        ("after.throw", "afterThrow"),
        ("before.value", "beforeValue"),
        ("after.value", "afterValue"),
        ("before.cell", "beforeCell"),
        ("after.cell", "afterCell"),
    ] {
        let _ = writeln!(script, "(declare-const {name} V)");
        watch(&mut script, label, name);
    }
    for phase in l.phases.iter().chain(&r.phases) {
        let _ = writeln!(script, "(assert {})", phase.base.aligned(&phase.head)?);
    }
    // A bound only affects discovery of a witness. Agreement on every
    // tested prefix never substitutes for the inductive proof.
    for turn in 0..5 {
        let choice = format!("eventSource{turn}");
        let _ = writeln!(script, "(declare-const {choice} V)");
        watch(&mut script, &format!("event[{turn}].source"), &choice);
        observe_turn(&script, left.entry, &l, &r, turn)?;
        if turn == 4 {
            break;
        }
        let nl = trace(&mut script, left, shared, &format!("next{turn}_l_"))?;
        let nr = trace(&mut script, right, shared, &format!("next{turn}_r_"))?;
        advance(&mut script, &l, &nl, &choice)?;
        advance(&mut script, &r, &nr, &choice)?;
        (l, r) = (nl, nr);
    }
    Err("recurring induction inconclusive, no confirmed short trace".into())
}

pub(super) fn compare(a: &Function, b: &Function) -> Result<(), String> {
    if !applies(a) || !applies(b) {
        return Err("recurring and non-recurring schedules differ".into());
    }
    let left = side(a)?;
    let right = side(b)?;
    if left.prefix != right.prefix || left.entry != right.entry {
        return Err("recurring entry domains or signatures differ".into());
    }
    for s in [&left, &right] {
        if !s.events.is_empty() || s.layouts.iter().any(|layout| !layout.is_empty()) {
            return Err("unsupported dynamic effects in recurring product".into());
        }
    }
    let shared =
        left.code.iter().zip(&right.code).take_while(|(l, r)| l == r && **l != RECURRING).count();
    let mut script = left.prefix.clone();
    script.push('\n');
    for line in &left.code[..shared] {
        let _ = writeln!(script, "{line}");
    }
    let _ = writeln!(script, ";@schedule recurring\n;@entry {}", left.entry);
    script.push_str(SELECTORS);
    let l = trace(&mut script, &left, shared, "")?;
    let r = trace(&mut script, &right, shared, "rhs_")?;
    let Err(failure) = induction(script.clone(), left.entry, &l, &r) else {
        return Ok(());
    };
    if failure.starts_with("Z3 found a counterexample") || failure == DIFFERENT_CELLS {
        // A failed fixed correspondence of interchangeable fresh objects
        // does not rule out another valid allocation bijection.
        let mut kinds = BTreeSet::new();
        for line in &left.code[..shared] {
            if let Some((_, kind)) = line.strip_prefix(";@couple ").and_then(|s| s.split_once(' '))
                && !kinds.insert(kind)
            {
                return Err("recurring allocation correspondence inconclusive".into());
            }
        }
        return replay(script, &left, &right, shared, l, r);
    }
    Err(failure)
}
