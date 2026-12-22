//! Proof provenance is derived from the linked IR, including cached functions.
//! A successful recheck removes the entire local group of assumptions at once.
use crate::ir::{Arithmetic, Function, Program, Stmt};
use crate::quality::{Options, feasible, meaningful};
use crate::vc::{self, FunctionStatus, ProgramReport};
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default, Serialize, Debug)]
pub struct Quality {
    pub assumptions: usize,
    pub trusted: usize,
    pub inconclusive: usize,
    pub conditional: usize,
    pub independent: usize,
    pub independent_contracted: usize,
    pub strict_coverage_percent: Option<usize>,
    pub functions: BTreeMap<String, Evidence>,
}
#[derive(Default, Serialize, Debug)]
pub struct Evidence {
    pub axioms: Vec<String>,
    pub conditional_on: BTreeSet<String>,
    pub local_assumptions: usize,
    pub verified_without_assumptions: Option<bool>,
    pub redundant_ensures: Vec<usize>,
    pub inferred: Vec<String>,
    pub mutations: BTreeMap<String, String>,
}

fn fingerprint(bytes: &[u8]) -> String {
    use std::fmt::Write as _;
    let mut key = String::with_capacity(64);
    for byte in Sha256::digest(bytes) {
        let _ = write!(key, "{byte:02x}");
    }
    key
}

fn erase(body: &mut Vec<Stmt>, labels: &mut Vec<String>) {
    body.retain_mut(|s| {
        match s {
            Stmt::Assume(e, _) => {
                labels.push(format!("{e:?}"));
                return false;
            }
            Stmt::Block(b) | Stmt::While { body: b, .. } | Stmt::ForOfVar { body: b, .. } => {
                erase(b, labels);
            }
            Stmt::If { then_branch, else_branch, .. } => {
                erase(then_branch, labels);
                erase(else_branch, labels);
            }
            Stmt::Try { try_block, catch_block, finally_block, .. } => {
                erase(try_block, labels);
                if let Some(b) = catch_block {
                    erase(b, labels);
                }
                erase(finally_block, labels);
            }
            _ => {}
        }
        true
    });
}
fn redundant(f: &Function) -> Vec<usize> {
    if f.arithmetic != Arithmetic::Kernel {
        return vec![];
    }
    let Ok(posts) =
        f.ensures.iter().map(crate::ir::BoolExpr::to_formula).collect::<Result<Vec<_>, _>>()
    else {
        return vec![];
    };
    posts
        .iter()
        .enumerate()
        .filter_map(|(i, g)| {
            let others = posts
                .iter()
                .enumerate()
                .filter(|(j, _)| *j != i)
                .map(|(_, e)| e.clone())
                .collect::<Vec<_>>();
            crate::kernel::prove_checked(&others, g).is_ok().then_some(i + 1)
        })
        .collect()
}
impl Quality {
    pub fn measure(p: &Program, r: &ProgramReport) -> Self {
        Self::build(p, r, &Options { quality: true, ..Options::default() })
    }
    pub(crate) fn build(p: &Program, r: &ProgramReport, opt: &Options) -> Self {
        let mut q = Self::default();
        let mut edges = BTreeMap::<String, Vec<String>>::new();
        let mut queue = std::collections::VecDeque::new();
        for f in &p.functions {
            let Some(entry) = r.functions.iter().find(|e| e.name == f.name) else { continue };
            let mut ev = Evidence::default();
            let valid = entry.status == FunctionStatus::Verified && feasible(entry);
            q.inconclusive += usize::from(
                entry.warnings.iter().any(|w| {
                    w.contains("vacuous assertion") || w.contains("unknown assertion reachability")
                }) || !feasible(entry)
                    || entry.errors.iter().any(|e| e.contains("vacuous")),
            );
            for dep in vc::collect_calls(&f.body) {
                edges.entry(dep).or_default().push(f.name.clone());
            }
            let origin = f.module_path.as_ref().map_or_else(
                || f.name.clone(),
                |path| format!("{path}:{}", f.source_name.as_ref().unwrap_or(&f.name)),
            );
            let mut stripped = f.clone();
            let mut labels = Vec::new();
            erase(&mut stripped.body, &mut labels);
            ev.local_assumptions = labels.len();
            q.assumptions += labels.len();
            if f.trusted {
                q.trusted += 1;
                stripped.body.clear();
                let label = format!(
                    "@trusted {origin} contract={}",
                    fingerprint(&crate::cache::semantic(&stripped))
                );
                ev.conditional_on.insert(label.clone());
                ev.axioms.push(label);
            }
            if !labels.is_empty() {
                // Include the path-specific substituted terms as well as syntactic occurrences.
                let rechecked = valid
                    && !f.trusted
                    && vc::verify_function(&stripped, p, r.mode).status == FunctionStatus::Verified;
                if valid {
                    ev.verified_without_assumptions = Some(rechecked);
                }
                let paths =
                    entry.axioms.iter().filter(|s| s.starts_with("assume: ")).collect::<Vec<_>>();
                let key =
                    fingerprint(&serde_json::to_vec(&paths).expect("serializable assumptions"));
                for (i, s) in labels.iter().enumerate() {
                    let label = format!("@assume {origin} #{} {s} paths={key}", i + 1);
                    if !rechecked {
                        ev.conditional_on.insert(label.clone());
                    }
                    ev.axioms.push(label);
                }
            }
            if !ev.axioms.is_empty() {
                queue.push_back(f.name.clone());
            }
            if valid && (opt.quality || opt.strength) {
                ev.redundant_ensures = redundant(f);
            }
            if opt.strength
                && valid
                && (meaningful(f)
                    || !f.ensures.is_empty()
                    || f.arithmetic == Arithmetic::Collections)
            {
                ev.mutations = crate::smt::strength(f, p, r.mode);
            }
            if opt.infer && !f.trusted {
                ev.inferred = entry
                    .warnings
                    .iter()
                    .filter(|s| s.starts_with("inferred and checked"))
                    .cloned()
                    .collect();
                if entry.status == FunctionStatus::Unverified || valid {
                    ev.inferred.extend(crate::smt::suggest(f, p, r.mode));
                }
            }
            q.functions.insert(f.name.clone(), ev);
        }
        while let Some(dep) = queue.pop_front() {
            let Some(callers) = edges.get(&dep) else { continue };
            let axioms = q.functions[&dep].axioms.clone();
            let conditions = q.functions[&dep].conditional_on.clone();
            for caller in callers {
                let e = q.functions.get_mut(caller).expect("linked caller");
                let before = e.axioms.len() + e.conditional_on.len();
                e.axioms.extend_from_slice(&axioms);
                e.axioms.sort();
                e.axioms.dedup();
                e.conditional_on.extend(conditions.iter().cloned());
                if before != e.axioms.len() + e.conditional_on.len() {
                    queue.push_back(caller.clone());
                }
            }
        }
        for entry in &r.functions {
            if entry.status != FunctionStatus::Verified || !feasible(entry) {
                continue;
            }
            let Some(e) = q.functions.get(&entry.name) else { continue };
            if e.conditional_on.is_empty() {
                q.independent += 1;
                q.independent_contracted +=
                    usize::from(p.functions.iter().any(|f| f.name == entry.name && meaningful(f)));
            } else {
                q.conditional += 1;
            }
        }
        q.strict_coverage_percent = (100 * q.independent_contracted).checked_div(r.functions.len());
        q
    }
    pub(crate) fn print(&self, o: &Options) {
        if o.quality {
            println!(
                "Proof Quality: {} independent, {} conditional, {} inconclusive, {} assumptions, {} trusted",
                self.independent,
                self.conditional,
                self.inconclusive,
                self.assumptions,
                self.trusted
            );
        }
        for (name, e) in &self.functions {
            if o.quality {
                for a in &e.axioms {
                    println!(
                        "{name}: {} {}",
                        if e.conditional_on.contains(a) { "conditional on" } else { "discharged" },
                        a.rsplit_once(' ').map_or(a.as_str(), |(source, _)| source)
                    );
                }
                for i in &e.redundant_ensures {
                    println!("{name}: redundant @ensures #{i}");
                }
            }
            for (expr, status) in &e.mutations {
                println!("Contract Strength {name}: {expr} => {status}");
            }
            for fact in &e.inferred {
                println!("{name}: {fact}");
            }
        }
    }
}
