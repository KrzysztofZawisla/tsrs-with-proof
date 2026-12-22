//! Product of two typed collection executions with shared input identities.
use super::proxy_product::{self, Layout};
use super::{Function, solve, watch};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

pub(super) type Observation = [String; 8];
#[derive(Clone)]
pub(super) struct Side<'a> {
    pub(super) prefix: String,
    pub(super) code: Vec<&'a str>,
    pub(super) exits: Vec<Observation>,
    pub(super) events: Vec<Observation>,
    pub(super) layouts: Vec<Layout>,
    exit_layouts: Vec<usize>,
    event_layouts: Vec<usize>,
    pub(super) edges: BTreeMap<String, BTreeMap<String, String>>,
    pub(super) bindings: std::collections::BTreeMap<&'a str, &'a str>,
    pub(super) entry: &'a str,
    pub(super) watches: Vec<&'a str>,
}
pub(super) fn side(f: &Function) -> Result<Side<'_>, String> {
    let Some([q]) = f.collection_query.as_deref() else {
        return Err("expected one non-recursive collection query".into());
    };
    let (prefix, rest) = q.split_once(";@begin ").ok_or("missing execution boundary")?;
    let (entry, body) = rest.split_once('\n').ok_or("missing entry")?;
    let (body, _) = body.split_once(";@end\n").ok_or("missing exit boundary")?;
    let (execution, checks) = q.split_once(";@end\n;@safety ").ok_or("missing product checks")?;
    let safety = checks.lines().next().ok_or("missing execution obligations")?;
    if safety != "(or false )" {
        let query = format!(
            "{execution}(assert {safety})\n(check-sat-using (then simplify solve-eqs elim-term-ite simplify smt))"
        );
        let mut warnings = vec![];
        solve(&query, &mut warnings).map_err(|e| format!("unproved execution check ({e})"))?;
        if !warnings.is_empty() {
            return Err("unknown domain feasibility".into());
        }
    }
    let mut side = Side {
        prefix: prefix
            .lines()
            .filter(|l| {
                !l.starts_with(";@entry ")
                    && !l.starts_with(";@watch ")
                    && !l.starts_with(";@contract Ensures ")
                    && !l.starts_with(";@contract Signals ")
            })
            .collect::<Vec<_>>()
            .join("\n"),
        code: vec![],
        exits: vec![],
        events: vec![],
        layouts: vec![],
        exit_layouts: vec![],
        event_layouts: vec![],
        edges: BTreeMap::new(),
        bindings: BTreeMap::new(),
        entry,
        watches: prefix.lines().filter(|l| l.starts_with(";@watch ")).collect(),
    };
    let coupled: BTreeSet<_> = body
        .lines()
        .filter_map(|s| s.strip_prefix(";@couple ")?.split_whitespace().next())
        .collect();
    let mut head = false;
    for line in body.lines() {
        if line == ";@head-start" {
            head = true;
        }
        if line == ";@head-end" {
            head = false;
        }
        if let Some(json) = line.strip_prefix(";@observe ") {
            let observation: Observation = serde_json::from_str(json).map_err(|e| e.to_string())?;
            if matches!(observation[0].as_str(), "return" | "throw") {
                side.exit_layouts.push(side.layouts.len());
                side.exits.push(observation);
            } else {
                side.event_layouts.push(side.layouts.len());
                side.events.push(observation);
            }
        } else if let Some(json) = line.strip_prefix(";@layout ") {
            side.layouts.push(serde_json::from_str(json).map_err(|e| e.to_string())?);
        } else if let Some(json) = line.strip_prefix(";@edge ") {
            let [owner, key, value]: [String; 3] =
                serde_json::from_str(json).map_err(|e| e.to_string())?;
            side.edges.entry(owner).or_default().insert(key, value);
        } else if let Some(binding) = line.strip_prefix(";@bind ") {
            let (id, hash) = binding.split_once(' ').ok_or("invalid binding record")?;
            side.bindings.entry(id).or_insert(hash);
        } else if line.starts_with(";@abstract ") && line != ";@abstract recurring" {
            return Err(format!("unsupported observation {line}"));
        } else if let Some(decl) = line.strip_prefix("(declare-const ") {
            if !head && !coupled.contains(decl.split_whitespace().next().unwrap_or("")) {
                return Err("cannot couple abstract heap or external choices".into());
            }
            side.code.push(line);
        } else if line.starts_with(";@watch ") {
            if line.starts_with(";@watch job[") {
                side.watches.push(line);
            }
        } else {
            side.code.push(line);
        }
    }
    if side.layouts.len() != side.exits.len() + side.events.len() {
        return Err("incomplete layout observations".into());
    }
    if side.exits.is_empty() || side.exits.len() > 128 || side.events.len() > 4096 {
        return Err("empty or oversized observation set".into());
    }
    Ok(side)
}

// Identifiers in lowerer terms are generated ASCII atoms. Preserve quoted
// string data and rename only whole identifiers defined after the split.
pub(super) fn rename_with_prefix(text: &str, names: &BTreeSet<&str>, prefix: &str) -> String {
    substitute(text, |atom| names.contains(atom).then(|| format!("{prefix}{atom}")))
}
fn substitute(text: &str, mut lookup: impl FnMut(&str) -> Option<String>) -> String {
    let mut out = String::new();
    for (i, piece) in text.split('"').enumerate() {
        if i > 0 {
            out.push('"');
        }
        if i % 2 == 1 {
            out.push_str(piece);
            continue;
        }
        for token in piece.split_inclusive(['(', ')', ' ', '\t']) {
            let name = token.trim_end_matches(['(', ')', ' ', '\t']);
            if let Some(new) = lookup(name) {
                out.push_str(&new);
                out.push_str(&token[name.len()..]);
            } else {
                out.push_str(token);
            }
        }
    }
    out
}
pub(super) fn mismatch(a: &Observation, b: &Observation) -> String {
    if a[0] != b[0] {
        return "true".into();
    }
    let mut goal = String::from("(or false");
    // Heap equality is extensional. The fresh selectors also expose the
    // differing address and property in a model. Stamps are representation
    // details, so compare the order relation on live keys instead.
    if a[3] != b[3] {
        let _ = write!(
            goal,
            " (distinct (select (select {} diffAddr) diffKey) (select (select {} diffAddr) diffKey))",
            a[3], b[3]
        );
    }
    if a[6..] != b[6..] {
        let before = |o: &Observation| {
            format!("(< (relRank {} {} diffKey) (relRank {} {} otherKey))", o[6], o[7], o[6], o[7])
        };
        let _ = write!(
            goal,
            " (and (or (= (kind diffAddr) 2) (= (kind diffAddr) 3)) (distinct (select (select {} diffAddr) (key diffKey)) hole) (distinct (select (select {} diffAddr) (key otherKey)) hole) (distinct {} {}))",
            a[3],
            a[3],
            before(a),
            before(b)
        );
    }
    for i in [2, 4, 5] {
        let (x, y) = (&a[i], &b[i]);
        if x != y {
            let _ = write!(goal, " (distinct {x} {y})");
        }
    }
    goal.push(')');
    goal
}
pub(super) const SELECTORS: &str = "(declare-const diffAddr Int)\n(declare-const diffKey V)\n(declare-const otherKey V)\n(define-fun relRank ((ord Order)(base Order)(k V)) Int (let ((stamp (select (select ord diffAddr) (key k)))) (ite (> stamp 0) stamp (- (abs (select (select base diffAddr) (key k)))))))\n";
mod alignment;
const MAX_PRODUCT_BYTES: usize = 4_000_000;
fn selectors(text: &str, index: usize) -> String {
    if index == 0 {
        return text.to_owned();
    }
    substitute(text, |atom| {
        matches!(atom, "diffAddr" | "diffKey" | "otherKey" | "relRank")
            .then(|| format!("p{index}_{atom}"))
    })
}
#[derive(Default)]
struct Difference {
    concrete: Vec<String>,
    layout: Vec<String>,
    events: Vec<String>,
    unknown: Vec<String>,
}
impl Difference {
    fn pair(
        &mut self,
        event: bool,
        guard: &str,
        (x, l): (&Observation, &Layout),
        (y, r): (&Observation, &Layout),
    ) {
        let goals = if event { &mut self.events } else { &mut self.concrete };
        goals.push(format!("(and {guard} {})", mismatch(x, y)));
        match proxy_product::compare(l, r) {
            Ok(goal) if goal != "false" => self.layout.push(format!("(and {guard} {goal})")),
            Err(_) => self.unknown.push(guard.to_owned()),
            _ => {}
        }
    }
}
// Compare events by their ordinal within the active path. The same trap can
// appear in both arms of a branch on only one side of the product.
fn ordinals(script: &mut String, id: &str, events: &[Observation]) -> Vec<String> {
    let mut ord = vec!["0".to_owned()];
    for (i, event) in events.iter().enumerate() {
        let name = format!("ordinal_{id}_{i}");
        let _ =
            writeln!(script, "(define-fun {name} () Int (+ {} (ite {} 1 0)))", ord[i], event[1]);
        ord.push(name);
    }
    ord
}
fn differences(
    l: &Side<'_>,
    r: &Side<'_>,
    script: &mut String,
    index: usize,
) -> Result<Difference, String> {
    let mut diff = Difference::default();
    for (i, x) in l.exits.iter().enumerate() {
        for (j, y) in r.exits.iter().enumerate() {
            diff.pair(
                false,
                &format!("(and {} {})", x[1], y[1]),
                (x, &l.layouts[l.exit_layouts[i]]),
                (y, &r.layouts[r.exit_layouts[j]]),
            );
        }
    }
    let aligned = l.events.len() == r.events.len()
        && l.events.iter().zip(&r.events).all(|(x, y)| x[1] == y[1]);
    if aligned {
        for (i, (x, y)) in l.events.iter().zip(&r.events).enumerate() {
            diff.pair(
                true,
                &x[1],
                (x, &l.layouts[l.event_layouts[i]]),
                (y, &r.layouts[r.event_layouts[i]]),
            );
        }
    } else {
        if l.events.len().saturating_mul(r.events.len()) > 16_384 {
            return Err("event alignment budget exceeded".into());
        }
        let a = ordinals(script, &format!("l{index}"), &l.events);
        let b = ordinals(script, &format!("r{index}"), &r.events);
        diff.events.push(format!("(distinct {} {})", a[l.events.len()], b[r.events.len()]));
        for (i, x) in l.events.iter().enumerate() {
            for (j, y) in r.events.iter().enumerate() {
                diff.pair(
                    true,
                    &format!("(and {} {} (= {} {}))", x[1], y[1], a[i], b[j]),
                    (x, &l.layouts[l.event_layouts[i]]),
                    (y, &r.layouts[r.event_layouts[j]]),
                );
            }
        }
    }
    for (label, side) in [("before", l), ("after", r)] {
        let mut guards = vec![];
        for (i, obs) in side.exits.iter().enumerate() {
            guards.push(obs[1].as_str());
            if index == 0 {
                watch(
                    script,
                    &format!("{label}[{i}].cell"),
                    &format!("(select (select {} diffAddr) diffKey)", obs[3]),
                );
                watch(script, &format!("{label}[{i}].active"), &obs[1]);
                watch(script, &format!("{label}[{i}].value"), &obs[2]);
            }
        }
        if !guards.contains(&"true") {
            diff.unknown.push(format!("(not (or {}))", guards.join(" ")));
        }
    }
    Ok(diff)
}
fn query(script: &str, entry: &str, goals: &[String], report: bool) -> Result<(), String> {
    let script = format!(
        "{script};@entry {entry}\n(assert (and {entry} {}))\n(check-sat-using (then (using-params simplify :blast-select-store true :expand-select-ite true) solve-eqs elim-term-ite simplify smt))",
        goals.join(" ")
    );
    if script.len() > MAX_PRODUCT_BYTES {
        return Err("heap product too large".into());
    }
    let mut warnings = vec![];
    super::decide(&script, &mut warnings, report)?;
    if !warnings.is_empty() {
        return Err("inconclusive entry feasibility".into());
    }
    Ok(())
}
pub(super) fn compare(a: &Function, b: &Function) -> Result<(), String> {
    if a.is_async != b.is_async
        || a.params != b.params
        || a.return_type != b.return_type
        || a.trusted
        || b.trusted
    {
        return Err("incompatible collection signatures".into());
    }
    if super::schedule_product::applies(a) || super::schedule_product::applies(b) {
        return super::schedule_product::compare(a, b);
    }
    let l = side(a)?;
    let r = side(b)?;
    if l.prefix != r.prefix || l.entry != r.entry {
        return Err("collection entry domains or signatures differ".into());
    }
    let mut script = l.prefix.clone();
    script.push('\n');
    let mut plans = alignment::Plans::new(&l, &r, &mut script)?;
    for line in &l.watches {
        let _ = writeln!(script, "{line}");
    }
    watch(&mut script, "heap.address", "diffAddr");
    watch(&mut script, "heap.key", "diffKey");
    let mut violations = vec![];
    let mut certain = vec![];
    let mut has_unknown = false;
    // A counterexample must defeat every bijection on ONE common input and
    // schedule. Each bijection may have its own distinguishing heap cell.
    // UNSAT for a subset of mappings is already a sound positive result.
    let base_len = script.len();
    let mut budget = 0;
    for index in 0.. {
        let other = plans.instantiate(&r, &mut script, index)?;
        script.push_str(&selectors(SELECTORS, index));
        let diff = differences(&l, &other, &mut script, index)?;
        // Report the kind of observation that distinguishes the first
        // correspondence, even when both functions return the same object.
        let mut known = "(or false".to_owned();
        for (name, terms) in
            [("exit", diff.concrete), ("event", diff.events), ("layout", diff.layout)]
        {
            if terms.is_empty() {
                continue;
            }
            let key = format!("diff_{name}_{index}");
            let goal = selectors(&terms.join(" "), index);
            let _ = writeln!(script, "(define-fun {key} () Bool (or {goal}))");
            if index == 0 {
                watch(&mut script, &format!("difference.{name}"), &key);
            }
            let _ = write!(known, " {key}");
        }
        known.push(')');
        let unknown = diff.unknown.join(" ");
        has_unknown |= !unknown.is_empty();
        let _ = writeln!(script, "(define-fun difference{index} () Bool {known})");
        certain.push(format!("difference{index}"));
        violations.push(format!("(or difference{index} {unknown})"));
        budget += violations[index].len();
        if script.len() + budget > MAX_PRODUCT_BYTES {
            return Err("heap bijection search budget exhausted".into());
        }
        let more = plans.advance();
        if more && !matches!(index, 0 | 7 | 63 | 511) {
            continue;
        }
        let result = query(&script, l.entry, &violations, !more && !has_unknown);
        if !matches!(&result, Err(e) if e.starts_with("Z3 found a counterexample")) {
            return result;
        }
        if more && index == 0 && plans.symbolic(&l, &r, &script[..base_len]).is_ok() {
            return Ok(());
        }
        if !more {
            if !has_unknown {
                return result;
            }
            return match query(&script, l.entry, &certain, true) {
                Ok(()) => Err("inconclusive layout, handler or exit coverage".into()),
                other => other,
            };
        }
    }
    unreachable!()
}
