//! Candidate bijections are streamed in mixed radix order. Align binding
//! names first as a search hint only. Each candidate is checked symbolically.
//! Input identities are never eligible for renaming.
use super::{Side, substitute};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

#[derive(Default)]
struct Group {
    left: Vec<String>,
    right: Vec<String>,
    indices: Vec<usize>,
}
impl Group {
    fn advance(&mut self) -> bool {
        let a = &mut self.indices;
        let Some(i) = a.windows(2).rposition(|pair| pair[0] < pair[1]) else {
            a.reverse();
            return false;
        };
        let j = a.iter().rposition(|x| *x > a[i]).expect("increasing pair");
        a.swap(i, j);
        a[i + 1..].reverse();
        true
    }
}
pub(super) struct Plans {
    groups: BTreeMap<String, Group>,
    definitions: BTreeMap<String, String>,
    constraints: Vec<String>,
}
fn names(side: &Side<'_>) -> Result<BTreeMap<String, Vec<String>>, String> {
    let mut groups = BTreeMap::<_, Vec<_>>::new();
    for line in &side.code {
        if let Some(tag) = line.strip_prefix(";@couple ") {
            let (id, kind) = tag.split_once(' ').ok_or("invalid coupling")?;
            groups.entry(kind.to_owned()).or_default().push(id.to_owned());
        }
    }
    Ok(groups)
}
fn definition(line: &str) -> Option<(&str, &str)> {
    line.strip_prefix("(define-fun ")?.split_once(' ')
}
// An existing object cannot refer to a future object or Symbol, even as a
// Map key or through a prototype. Give the input arrays arbitrary defaults,
// masking just those identities. This leaves input cycles unrestricted.
// Moving the fresh declarations ahead of h0 makes the definition closed.
fn initial_heap(
    script: &mut String,
    addresses: &[String],
    symbols: &[String],
) -> Result<BTreeSet<String>, String> {
    let mut relocated = BTreeSet::new();
    if addresses.is_empty() && symbols.is_empty() {
        return Ok(relocated);
    }
    let mut initial = String::new();
    for id in addresses.iter().chain(symbols) {
        let line = format!("(declare-const {id} Int)");
        let _ = writeln!(initial, "{line}");
        relocated.insert(line);
    }
    initial.push_str("(define-fun freshIdentity ((v V)) Bool (or false");
    for id in addresses {
        let _ = write!(initial, " (= v (obj {id}))");
    }
    for id in symbols {
        let _ = write!(initial, " (= v (sym {id}))");
    }
    initial.push_str(
        "))
(declare-const incoming Heap)
(define-fun h0 () Heap
 (lambda ((a Int)) (lambda ((k V))
  (let ((x (select (select incoming a) k)))
   (ite (or (freshIdentity x) (freshIdentity k)) hole x)))))",
    );
    let links = "(declare-const inputLinks Links)
(define-fun links0 () Links
 (lambda ((a Int)) (let ((x (select inputLinks a))) (ite (freshIdentity x) nil x))))";
    for (decl, definition) in
        [("(declare-const h0 Heap)", initial.as_str()), ("(declare-const links0 Links)", links)]
    {
        let i = script.find(decl).ok_or("missing input heap declaration")?;
        script.replace_range(i..i + decl.len(), definition);
    }
    Ok(relocated)
}

// Paired roots often force a correspondence even when every local was
// renamed. Traverse matching edge labels without unfolding cycles. A path
// or overwrite can invalidate a hint, so never restrict the search by it.
fn rooted(l: &Side<'_>, r: &Side<'_>) -> BTreeMap<String, String> {
    fn id(s: &str) -> Option<&str> {
        s.strip_prefix("(obj ")?.strip_suffix(')')
    }
    let mut hints = BTreeMap::new();
    let mut todo = l.exits.iter().zip(&r.exits).map(|(x, y)| (&x[2], &y[2])).collect::<Vec<_>>();
    while let Some((x, y)) = todo.pop() {
        let (Some(a), Some(b)) = (id(x), id(y)) else {
            continue;
        };
        if hints.contains_key(b) {
            continue;
        }
        hints.insert(b.to_owned(), a.to_owned());
        if let (Some(left), Some(right)) = (l.edges.get(x), r.edges.get(y)) {
            for (key, z) in left {
                if let Some(w) = right.get(key) {
                    todo.push((z, w));
                }
            }
        }
    }
    hints
}
impl Plans {
    pub(super) fn new(l: &Side<'_>, r: &Side<'_>, script: &mut String) -> Result<Self, String> {
        let mut groups = BTreeMap::new();
        let mut other = names(r)?;
        let paths = rooted(l, r);
        let mut addresses = vec![];
        let mut symbols = vec![];
        for (kind, left) in names(l)? {
            let Some(right) = other.remove(&kind) else {
                return Err("unmatched allocation or task kinds".into());
            };
            if left.len() != right.len() {
                return Err("allocation counts or task topologies differ".into());
            }
            if kind == "symbol" {
                symbols.extend_from_slice(&left);
            }
            if kind.starts_with("allocation ") {
                addresses.extend_from_slice(&left);
            }
            let mut candidates = left;
            let mut available: BTreeMap<String, usize> =
                candidates.iter().enumerate().map(|(i, k)| (k.clone(), i)).collect();
            let hints: BTreeMap<_, _> = candidates
                .iter()
                .filter_map(|k| Some((l.bindings.get(k.as_str())?, k.clone())))
                .collect();
            for (i, key) in right.iter().enumerate() {
                if let Some(id) =
                    paths.get(key).or_else(|| hints.get(r.bindings.get(key.as_str())?))
                    && let Some(&j) = available.get(id)
                    && j >= i
                {
                    candidates.swap(i, j);
                    available.insert(candidates[j].clone(), j);
                    available.insert(candidates[i].clone(), i);
                }
            }
            groups.insert(
                kind,
                Group { left: candidates, indices: (0..right.len()).collect(), right },
            );
        }
        if !other.is_empty() {
            return Err("unmatched allocations or tasks".into());
        }
        let relocated = initial_heap(script, &addresses, &symbols)?;
        let mut definitions = BTreeMap::new();
        let mut constraints = vec![];
        let mut fresh = false;
        for &line in &l.code {
            if relocated.contains(line) {
                continue;
            }
            let _ = writeln!(script, "{line}");
            match line {
                ";@fresh" => fresh = true,
                ";@endFresh" => fresh = false,
                _ if line.starts_with(";@couple ") || line.starts_with("(declare-const ") => {}
                _ => {
                    if let Some((id, body)) = definition(line) {
                        definitions.entry(body.to_owned()).or_insert_with(|| id.to_owned());
                    } else if !fresh {
                        constraints.push(line.to_owned());
                    }
                }
            }
        }
        // All dynamic creations are fresh, even after the last local alias
        // dies. A reference can still be retained in any shared heap cell.
        if symbols.len() > 1 {
            let _ = writeln!(script, "(assert (distinct {}))", symbols.join(" "));
        }
        if addresses.len() > 1 {
            let _ = writeln!(script, "(assert (distinct {}))", addresses.join(" "));
        }
        if !relocated.is_empty() {
            for (kind, group) in &groups {
                if kind.starts_with("declaration ") {
                    for id in &group.left {
                        let _ = writeln!(script, "(assert (not (freshIdentity (obj {id}))))");
                    }
                }
            }
        }
        Ok(Self { groups, definitions, constraints })
    }
    pub(super) fn advance(&mut self) -> bool {
        self.groups.values_mut().any(Group::advance)
    }
    // Quantify the images of fresh addresses instead of enumerating all
    // permutations. A permutation must work for all cells on the same input.
    pub(super) fn symbolic(&self, l: &Side<'_>, r: &Side<'_>, base: &str) -> Result<(), String> {
        if !self.groups.values().any(|g| g.left.len() >= 4)
            || [l, r]
                .iter()
                .any(|s| !s.events.is_empty() || s.layouts.iter().any(|x| !x.is_empty()))
        {
            return Err("not a plain graph".into());
        }
        let mut variables = String::new();
        let mut legal = "(and true".to_owned();
        for group in self.groups.values().filter(|g| g.left.len() > 1) {
            let mut ids = vec![];
            for id in &group.right {
                let v = format!("image_{id}");
                let _ = write!(variables, " ({v} Int)");
                legal.push_str(" (or");
                for cand in &group.left {
                    let _ = write!(legal, " (= {v} {cand})");
                }
                legal.push(')');
                ids.push(v);
            }
            let _ = write!(legal, " (distinct {})", ids.join(" "));
        }
        legal.push(')');
        let mut defs = String::new();
        let other = self.instantiate(r, &mut defs, usize::MAX)?;
        let mut goal = format!("(forall ({variables}) (=> {legal} ");
        let mut depth = 2;
        for line in defs.lines() {
            if let Some((id, body)) = definition(line) {
                let (_, term) = body
                    .strip_prefix("() ")
                    .and_then(|s| s.split_once(' '))
                    .ok_or("unsupported definition")?;
                let _ = write!(goal, "(let (({id} {term}) ");
            } else {
                let term = line
                    .strip_prefix("(assert ")
                    .and_then(|s| s.strip_suffix(')'))
                    .ok_or("unsupported constraint")?;
                let _ = write!(goal, "(=> {term} ");
            }
            depth += 1;
        }
        let diff = super::differences(l, &other, &mut String::new(), 1)?;
        let bad = diff.concrete.into_iter().chain(diff.unknown).collect::<Vec<_>>().join(" ");
        if bad.contains("relRank") {
            return Err("ordered graph".into());
        }
        let _ = write!(goal, "(exists ((diffAddr Int)(diffKey V)) (or {bad}))");
        goal.push_str(&")".repeat(depth));
        // SAT or unknown only triggers the original checked search.
        super::query(base, l.entry, &[goal], false)
    }

    pub(super) fn instantiate<'a>(
        &self,
        right: &Side<'a>,
        script: &mut String,
        index: usize,
    ) -> Result<Side<'a>, String> {
        let mut names = BTreeMap::<String, String>::new();
        for group in self.groups.values() {
            for (key, i) in group.right.iter().zip(&group.indices) {
                names.insert(
                    key.clone(),
                    if index == usize::MAX && group.left.len() > 1 {
                        format!("image_{key}")
                    } else {
                        group.left[*i].clone()
                    },
                );
            }
        }
        let mut constraints = vec![];
        let mut fresh = false;
        for &line in &right.code {
            if line == ";@fresh" {
                fresh = true;
                continue;
            }
            if line == ";@endFresh" {
                fresh = false;
                continue;
            }
            if line.starts_with(";@couple ") {
                continue;
            }
            if let Some(decl) = line.strip_prefix("(declare-const ") {
                if !names.contains_key(decl.split_whitespace().next().unwrap_or("")) {
                    return Err("unpaired nondeterministic input".into());
                }
                continue;
            }
            if let Some((id, expr)) = definition(line) {
                let body = substitute(expr, |atom| names.get(atom).cloned());
                let new = self.definitions.get(&body).cloned().unwrap_or_else(|| {
                    let symbol = format!("rhs{index}_{id}");
                    let _ = writeln!(script, "(define-fun {symbol} {body}");
                    symbol
                });
                names.insert(id.into(), new);
            } else {
                let text = substitute(line, |atom| names.get(atom).cloned());
                if fresh && text.starts_with("(assert ") {
                    let _ = writeln!(script, "{text}");
                } else {
                    constraints.push(text);
                }
            }
        }
        if self.constraints != constraints {
            return Err("unmatched environmental constraints or task sources".into());
        }
        let mut result = right.clone();
        let rename = |text: &str| substitute(text, |atom| names.get(atom).cloned());
        for obs in result.exits.iter_mut().chain(&mut result.events) {
            for term in &mut obs[1..] {
                *term = rename(term);
            }
        }
        for layout in &mut result.layouts {
            layout.rename(rename);
        }
        Ok(result)
    }
}
