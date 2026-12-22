//! Relational checking of trusted collection lowerer output. Share the
//! declarations and constraints for inputs, allocations and task ranks.
//! After divergence only deterministic definitions are admitted.
use super::{Function, solve, watch};
use std::collections::BTreeSet;
use std::fmt::Write as _;

type Observation = [String; 8];
struct Side<'a> {
    prefix: String,
    code: Vec<&'a str>,
    exits: Vec<Observation>,
    events: Vec<Observation>,
    handlers: Vec<&'a str>,
    entry: &'a str,
    watches: Vec<&'a str>,
}
fn side(f: &Function) -> Result<Side<'_>, String> {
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
        handlers: vec![],
        entry,
        watches: prefix.lines().filter(|l| l.starts_with(";@watch ")).collect(),
    };
    let coupled: BTreeSet<_> = body
        .lines()
        .filter_map(|s| s.strip_prefix(";@couple ")?.split_whitespace().next())
        .collect();
    for line in body.lines() {
        if let Some(json) = line.strip_prefix(";@observe ") {
            let observation: Observation = serde_json::from_str(json).map_err(|e| e.to_string())?;
            if matches!(observation[0].as_str(), "return" | "throw") {
                side.exits.push(observation);
            } else {
                side.events.push(observation);
            }
        } else if line.starts_with(";@handler ") {
            side.handlers.push(line);
        } else if line.starts_with(";@abstract ") {
            return Err(format!("unsupported observation {line}"));
        } else if let Some(decl) = line.strip_prefix("(declare-const ") {
            if !coupled.contains(decl.split_whitespace().next().unwrap_or("")) {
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
    if side.exits.is_empty() || side.exits.len() > 64 || side.events.len() > 512 {
        return Err("empty or oversized observation set".into());
    }
    Ok(side)
}

// Identifiers in lowerer terms are generated ASCII atoms. Preserve quoted
// string data and rename only whole identifiers defined after the split.
fn rename(text: &str, names: &BTreeSet<&str>) -> String {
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
            if names.contains(name) {
                out.push_str("rhs_");
            }
            out.push_str(token);
        }
    }
    out
}
fn mismatch(a: &Observation, b: &Observation) -> String {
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
pub(super) fn compare(a: &Function, b: &Function) -> Result<(), String> {
    if a.is_async != b.is_async
        || a.params != b.params
        || a.return_type != b.return_type
        || a.trusted
        || b.trusted
    {
        return Err("incompatible collection signatures".into());
    }
    let l = side(a)?;
    let mut r = side(b)?;
    if l.prefix != r.prefix || l.entry != r.entry {
        return Err("collection entry domains or signatures differ".into());
    }
    let common = l.code.iter().zip(&r.code).take_while(|(a, b)| a == b).count();
    let mut names = BTreeSet::new();
    for tail in [&l.code[common..], &r.code[common..]] {
        for line in tail {
            if !line.starts_with("(define-fun ") {
                return Err("allocation, abstraction or schedule constraints diverged".into());
            }
        }
    }
    for line in &r.code[common..] {
        names.insert(line.split_whitespace().nth(1).ok_or("invalid definition")?);
    }
    let mut script = l.prefix.clone();
    script.push('\n');
    for line in &l.code {
        let _ = writeln!(script, "{line}");
    }
    for line in &r.code[common..] {
        let _ = writeln!(script, "{}", rename(line, &names));
    }
    for obs in r.exits.iter_mut().chain(&mut r.events) {
        for term in &mut obs[1..] {
            *term = rename(term, &names);
        }
    }
    for line in &l.watches {
        let _ = writeln!(script, "{line}");
    }
    let _ = writeln!(script, ";@entry {}", l.entry);
    script.push_str("(declare-const diffAddr Int)\n(declare-const diffKey V)\n(declare-const otherKey V)\n(define-fun relRank ((ord Order)(base Order)(k V)) Int (let ((stamp (select (select ord diffAddr) (key k)))) (ite (> stamp 0) stamp (- (abs (select (select base diffAddr) (key k)))))))\n");
    watch(&mut script, "heap.address", "diffAddr");
    watch(&mut script, "heap.key", "diffKey");
    let mut bad = vec![];
    let mut guard_changes = vec![];
    for (label, side) in [("before", &l), ("after", &r)] {
        let mut guards = vec![];
        for (i, obs) in side.exits.iter().enumerate() {
            guards.push(obs[1].as_str());
            watch(
                &mut script,
                &format!("{label}[{i}].cell"),
                &format!("(select (select {} diffAddr) diffKey)", obs[3]),
            );
            watch(&mut script, &format!("{label}[{i}].active"), &obs[1]);
            watch(&mut script, &format!("{label}[{i}].value"), &obs[2]);
        }
        // Missing paths are never evidence of a difference or equivalence.
        let coverage = format!(
            "{script}(assert (and {} (not (or {}))))\n(check-sat)",
            l.entry,
            guards.join(" ")
        );
        if guards != ["true"] && solve(&coverage, &mut vec![]).is_err() {
            return Err(format!("{label} exit coverage inconclusive"));
        }
    }
    for x in &l.exits {
        for y in &r.exits {
            bad.push(format!("(and {} {} {})", x[1], y[1], mismatch(x, y)));
        }
    }
    if l.events.len() != r.events.len() {
        return Err("unaligned Proxy or queue trace".into());
    }
    for (x, y) in l.events.iter().zip(&r.events) {
        if x[0] != y[0] {
            return Err("unaligned Proxy or queue events".into());
        }
        if x[1] != y[1] {
            guard_changes.push(format!("(distinct {} {})", x[1], y[1]));
        }
        bad.push(format!("(and {} {} {})", x[1], y[1], mismatch(x, y)));
    }
    if !guard_changes.is_empty() {
        let alignment = format!(
            "{script}(assert (and {} (or {})))\n(check-sat)",
            l.entry,
            guard_changes.join(" ")
        );
        if solve(&alignment, &mut vec![]).is_err() {
            return Err("unaligned event guards".into());
        }
    }
    let _ = writeln!(
        script,
        "(assert (and {} (or {})))\n(check-sat-using (then simplify solve-eqs elim-term-ite simplify smt))",
        l.entry,
        bad.join(" ")
    );
    if script.len() > 4_000_000 {
        return Err("heap product too large".into());
    }
    let mut warnings = vec![];
    solve(&script, &mut warnings)?;
    if !warnings.is_empty() {
        return Err("inconclusive entry feasibility".into());
    }
    if l.handlers != r.handlers
        || (!l.handlers.is_empty() && (!names.is_empty() || l.code.len() != common))
    {
        return Err("unmatched handler or event guards".into());
    }
    Ok(())
}
