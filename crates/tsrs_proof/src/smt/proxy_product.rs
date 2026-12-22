//! Symbolic observations of state that is not stored in ordinary heap cells.
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::fmt::Write as _;

#[derive(Clone, Debug, Default, Deserialize, Serialize)]
pub struct Layout {
    pub nodes: Vec<Node>,
    pub unsupported: bool,
}

#[derive(Clone, Debug, Default, Deserialize, Serialize)]
pub struct Node {
    pub owner: String,
    pub kind: String,
    pub guard: Option<String>,
    pub edges: BTreeMap<String, String>,
    pub code: BTreeMap<String, String>,
    pub captures: BTreeMap<String, Capture>,
    pub descriptors: Vec<Descriptor>,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct Capture {
    pub location: Option<String>,
    pub value: String,
    pub integer: bool,
}

#[derive(Clone, Debug, Deserialize, Serialize, PartialEq, Eq)]
pub struct Descriptor {
    pub key: String,
    pub locked: bool,
    pub enumerable: bool,
    pub accessor: bool,
    pub getter: Option<String>,
    pub setter: Option<String>,
    pub method: Option<String>,
}

impl Layout {
    pub(super) fn is_empty(&self) -> bool {
        self.nodes.is_empty() && !self.unsupported
    }

    pub(super) fn rename(&mut self, mut f: impl FnMut(&str) -> String) {
        for node in &mut self.nodes {
            node.owner = f(&node.owner);
            if let Some(guard) = &mut node.guard {
                *guard = f(guard);
            }
            for v in node.edges.values_mut() {
                *v = f(v);
            }
            for c in node.captures.values_mut() {
                c.value = f(&c.value);
            }
            for d in &mut node.descriptors {
                d.key = f(&d.key);
                for v in [&mut d.getter, &mut d.setter, &mut d.method].into_iter().flatten() {
                    *v = f(v);
                }
            }
        }
    }
}

// A key can be symbolic. Inclusion in both directions compares sets of
// descriptors without using their serialization order or a chosen model for
// the keys. The product checks for an existentially distinguishing diffKey.
fn missing_descriptors(goal: &mut String, left: &[Descriptor], right: &[Descriptor]) {
    for d in left {
        if right.contains(d) {
            continue;
        }
        let _ = write!(goal, " (and (= diffKey {}) (not (or false", d.key);
        for r in right {
            if (d.locked, d.enumerable, d.accessor) != (r.locked, r.enumerable, r.accessor) {
                continue;
            }
            if d.key != r.key && d.key.starts_with("(txt \"") && r.key.starts_with("(txt \"") {
                continue;
            }
            let _ = write!(goal, " (and (= diffKey {})", r.key);
            for (v, w) in [(&d.getter, &r.getter), (&d.setter, &r.setter), (&d.method, &r.method)] {
                if v != w {
                    let _ = write!(
                        goal,
                        " (= {} {})",
                        v.as_deref().unwrap_or("undef"),
                        w.as_deref().unwrap_or("undef")
                    );
                }
            }
            goal.push(')');
        }
        goal.push_str(")))");
    }
}

// Two closures allocated in mutually exclusive branches need not agree
// about aliasing. Check location identity only for simultaneously live pairs.
#[derive(Default)]
struct Locations<'a>(BTreeMap<&'a str, Vec<(&'a str, &'a str)>>);
impl<'a> Locations<'a> {
    fn relate(&mut self, from: &'a str, to: &'a str, guard: &'a str, differences: &mut String) {
        let entries = self.0.entry(from).or_default();
        if entries.contains(&(to, guard)) {
            return;
        }
        for &(other, path) in entries.iter() {
            if other != to {
                let _ = write!(differences, " (and {guard} {path})");
            }
        }
        entries.push((to, guard));
    }
}

// Owners already use the product's candidate bijection. Lexical locations
// are separate from JS addresses and can only be observed through captures.
// Establish their bijection across all live methods and inline traps together.
pub(super) fn compare(a: &Layout, b: &Layout) -> Result<String, String> {
    if a.unsupported || b.unsupported {
        return Err("unsupported opaque or incomplete handler observation".into());
    }
    if a.is_empty() && b.is_empty() {
        return Ok("false".into());
    }
    let mut rhs = BTreeMap::new();
    for n in &b.nodes {
        if rhs.insert((&n.kind, &n.owner), n).is_some() {
            return Err("ambiguous handler identity".into());
        }
    }
    let mut forward = Locations::default();
    let mut backward = Locations::default();
    let mut goal = String::from("(or false");
    for left in &a.nodes {
        let right = rhs.remove(&(&left.kind, &left.owner)).ok_or("unaligned handler identity")?;
        let active = left.guard.as_deref().unwrap_or("true");
        let other = right.guard.as_deref().unwrap_or("true");
        if active != other {
            let _ = write!(goal, " (distinct {active} {other})");
        }
        if active == "false" || other == "false" {
            continue;
        }
        if left.code != right.code || !left.captures.keys().eq(right.captures.keys()) {
            return Err("unmatched handler code or lexical scope".into());
        }
        if !left.edges.keys().eq(right.edges.keys()) {
            return Err("unmatched handler edge".into());
        }
        let mut delta = String::new();
        for (k, v) in &left.edges {
            let w = &right.edges[k];
            if v != w {
                let _ = write!(delta, " (distinct {v} {w})");
            }
        }
        if left.descriptors != right.descriptors {
            missing_descriptors(&mut delta, &left.descriptors, &right.descriptors);
            missing_descriptors(&mut delta, &right.descriptors, &left.descriptors);
        }
        for (name, x) in &left.captures {
            let y = &right.captures[name];
            if x.integer != y.integer {
                return Err("incompatible capture sorts".into());
            }
            match (&x.location, &y.location) {
                (Some(i), Some(j)) => {
                    forward.relate(i, j, active, &mut goal);
                    backward.relate(j, i, other, &mut goal);
                }
                (None, None) => {}
                _ => return Err("incompatible capture locations".into()),
            }
            if x.value != y.value {
                let _ = write!(delta, " (distinct {} {})", x.value, y.value);
            }
        }
        if !delta.is_empty() {
            let _ = write!(goal, " (and {active} {other} (or false{delta}))");
        }
    }
    if !rhs.is_empty() {
        return Err("unaligned handler identity".into());
    }
    goal.push(')');
    Ok(goal)
}
