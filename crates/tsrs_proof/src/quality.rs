//! CI policies are separate from logical proof verdicts.
use crate::ir::{Arithmetic, BoolExpr, Function, Program};
use crate::vc::{FunctionStatus, ProgramReport};
use serde::{Deserialize, Serialize};
use std::cell::Cell;
use std::collections::BTreeMap;
use std::io::Write as _;

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Limits {
    pub jobs: usize,
    pub timeout: u64,
    pub memory: Option<u32>,
}
impl Default for Limits {
    fn default() -> Self {
        Self { jobs: 1, timeout: 12000, memory: None }
    }
}
thread_local! { static ACTIVE: Cell<Limits> = Cell::new(Limits::default()); }
pub(crate) fn limits() -> Limits {
    ACTIVE.get()
}
pub(crate) struct Reset(Limits);
pub(crate) fn configure(s: Limits) -> Reset {
    Reset(ACTIVE.replace(s))
}
impl Drop for Reset {
    fn drop(&mut self) {
        ACTIVE.set(self.0);
    }
}
pub fn with_limits<T>(settings: Limits, run: impl FnOnce() -> T) -> T {
    let _reset = Reset(ACTIVE.replace(settings));
    run()
}
pub(crate) fn parallel<T: Sync, R: Send>(items: &[T], run: impl Fn(&T) -> R + Sync) -> Vec<R> {
    let config = limits();
    let workers = config.jobs.clamp(1, 64).min(items.len());
    if workers < 2 {
        return items.iter().map(run).collect();
    }
    std::thread::scope(|scope| {
        let run = &run;
        let mut handles = Vec::new();
        for start in 0..workers {
            let job = move || {
                with_limits(Limits { jobs: 1, ..config }, || {
                    items
                        .iter()
                        .enumerate()
                        .skip(start)
                        .step_by(workers)
                        .map(|(i, f)| (i, run(f)))
                        .collect::<Vec<_>>()
                })
            };
            match std::thread::Builder::new().stack_size(16 * 1024 * 1024).spawn_scoped(scope, job)
            {
                Ok(h) => handles.push(Ok(h)),
                Err(_) => handles.push(Err(job())),
            }
        }
        let mut all = Vec::with_capacity(items.len());
        for h in handles {
            all.extend(match h {
                Ok(handle) => handle.join().unwrap_or_else(|e| std::panic::resume_unwind(e)),
                Err(v) => v,
            });
        }
        all.sort_unstable_by_key(|(i, _)| *i);
        all.into_iter().map(|(_, r)| r).collect()
    })
}

fn collection(f: &Function) -> Vec<String> {
    f.collection_query
        .as_ref()
        .and_then(|q| q.first())
        .into_iter()
        .flat_map(|q| {
            q.lines().filter_map(|line| line.strip_prefix(";@contract ").map(String::from))
        })
        .collect()
}
pub(super) fn feasible(entry: &crate::vc::FunctionReport) -> bool {
    !entry.warnings.iter().any(|w| {
        w.contains("inconclusive dependency")
            || w.contains("inconsistent @assume")
            || w.contains("inconsistent entry")
            || w.contains("could not establish entry feasibility")
    })
}
pub(super) fn meaningful(f: &Function) -> bool {
    let useful = |e: &BoolExpr| {
        if matches!(e, BoolExpr::True) {
            return false;
        }
        if f.arithmetic != Arithmetic::Kernel {
            return true;
        }
        // Only discard a clause if the kernel can establish it with no
        // premises. Harder tautologies can still escape this screen.
        !e.to_formula().is_ok_and(|g| crate::kernel::prove_checked(&[], &g).is_ok())
    };
    f.ensures.iter().any(useful)
        || f.signals.iter().any(|(e, _)| useful(e))
        || f.no_throw
        || collection(f).iter().any(|s| {
            matches!(s.split_once(' '),Some(("Ensures"|"Signals",text)) if text!="true")
                || s.starts_with("Pure ")
                || s.starts_with("Preserves ")
                || s.starts_with("Modifies ")
                || s.starts_with("Reads ")
        })
}
#[derive(Default, Serialize, Debug)]
pub struct ModuleCoverage {
    pub functions: usize,
    pub contracted_verified: usize,
    pub verified: usize,
}
#[derive(Default, Serialize, Debug)]
pub struct Coverage {
    pub functions: usize,
    pub verified: usize,
    pub trusted: usize,
    pub unverified: usize,
    pub failed: usize,
    pub unsupported: usize,
    pub contracted_verified: usize,
    pub inconclusive_entries: usize,
    pub coverage_percent: Option<usize>,
    pub total_verified: usize,
    pub obligations: usize,
    pub proved: usize,
    pub kernel_verified: usize,
    pub core_validated: usize,
    pub modules: BTreeMap<String, ModuleCoverage>,
}
impl Coverage {
    pub fn measure(p: &Program, r: &ProgramReport) -> Self {
        let mut c =
            Self { functions: r.functions.len(), core_validated: r.core.len(), ..Self::default() };
        for entry in &r.functions {
            let m = c.modules.entry(entry.module_path.clone().unwrap_or_default()).or_default();
            m.functions += 1;
            c.inconclusive_entries += usize::from(!feasible(entry));
            c.obligations += entry.obligations.len();
            c.proved += entry.obligations.iter().filter(|o| o.proved).count();
            match entry.status {
                FunctionStatus::Verified => {
                    c.verified += 1;
                    m.verified += 1;
                    if let Some(f) = p.functions.iter().find(|f| f.name == entry.name) {
                        if meaningful(f) && feasible(entry) {
                            c.contracted_verified += 1;
                            m.contracted_verified += 1;
                        }
                        c.total_verified += usize::from(f.total);
                        c.kernel_verified += usize::from(f.arithmetic == Arithmetic::Kernel);
                    }
                }
                FunctionStatus::Failed => c.failed += 1,
                FunctionStatus::Trusted => c.trusted += 1,
                FunctionStatus::Unsupported => c.unsupported += 1,
                FunctionStatus::Unverified => c.unverified += 1,
            }
        }
        c.coverage_percent = (c.contracted_verified * 100).checked_div(c.functions);
        c
    }
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Contract {
    #[serde(default)]
    axioms: Vec<String>,
    signature: String,
    arithmetic: Arithmetic,
    requires: Vec<BoolExpr>,
    ensures: Vec<BoolExpr>,
    signals: Vec<BoolExpr>,
    total: bool,
    no_throw: bool,
    never_panics: bool,
    collection: Vec<String>,
}
impl Contract {
    fn new(f: &Function) -> Self {
        Self {
            axioms: Vec::new(),
            arithmetic: f.arithmetic,
            signature: format!(
                "{:?} {:?} {:?} async={} heap={} finite={}",
                f.params, f.return_type, f.arithmetic, f.is_async, f.heap, f.finite
            ),
            requires: f.requires.clone(),
            ensures: f.ensures.clone(),
            signals: f.signals.iter().map(|(e, _)| e.clone()).collect(),
            total: f.total,
            no_throw: f.no_throw,
            never_panics: f.never_panics,
            collection: collection(f),
        }
    }
}
pub(crate) fn preserves(old: &Function, new: &Function) -> bool {
    let a = Contract::new(old);
    let b = Contract::new(new);
    let linear = a.arithmetic == Arithmetic::Kernel;
    a.signature == b.signature
        && implies(&a.requires, &b.requires, linear)
        && implies(&b.ensures, &a.ensures, linear)
        && a.signals == b.signals
        && a.collection == b.collection
        && (!a.total || b.total)
        && (!a.no_throw || b.no_throw)
        && (!a.never_panics || b.never_panics)
}
fn implies(assume: &[BoolExpr], goals: &[BoolExpr], linear: bool) -> bool {
    if goals.iter().all(|e| assume.contains(e)) {
        return true;
    }
    if !linear {
        return false;
    }
    let Ok(ctx) = assume.iter().map(BoolExpr::to_formula).collect::<Result<Vec<_>, _>>() else {
        return false;
    };
    goals
        .iter()
        .all(|g| g.to_formula().is_ok_and(|goal| crate::kernel::prove_checked(&ctx, &goal).is_ok()))
}
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Baseline {
    version: u32,
    exports: BTreeMap<String, Contract>,
}
#[derive(Default)]
pub(crate) struct Options {
    pub limits: Limits,
    pub quality: bool,
    pub strength: bool,
    pub infer: bool,
    pub equivalent: bool,
    pub no_assumptions: bool,
    pub no_trusted: bool,
    pub reject_vacuous: bool,
    pub strict_coverage: bool,
    pub public: bool,
    pub coverage: bool,
    pub minimum: Option<usize>,
    pub save: Option<String>,
    pub check: Option<String>,
}
impl Options {
    pub fn evidence(&self, p: &Program, r: &ProgramReport, json: bool) -> crate::analysis::Quality {
        if json || self.analysis() || self.api() {
            crate::analysis::Quality::build(p, r, self)
        } else {
            crate::analysis::Quality::default()
        }
    }
    pub fn analysis(&self) -> bool {
        self.quality
            || self.strength
            || self.infer
            || self.no_assumptions
            || self.no_trusted
            || self.reject_vacuous
            || self.strict_coverage
    }
    pub fn api(&self) -> bool {
        self.public || self.save.is_some() || self.check.is_some()
    }
    pub fn audit(
        &self,
        p: &Program,
        r: &ProgramReport,
        exports: Option<&BTreeMap<String, String>>,
        json: bool,
        q: &crate::analysis::Quality,
    ) -> Result<(), String> {
        if !json {
            q.print(self);
        }
        if self.reject_vacuous && q.inconclusive > 0 {
            return Err("vacuous or inconclusive entry or assumption".into());
        }
        if self.no_assumptions && q.assumptions > 0 {
            return Err("forbidden @assume".into());
        }
        if self.no_trusted && q.trusted > 0 {
            return Err("forbidden @trusted".into());
        }
        if self.coverage || self.minimum.is_some() || self.strict_coverage {
            let mut c = Coverage::measure(p, r);
            if self.strict_coverage {
                c.contracted_verified = q.independent_contracted;
                c.coverage_percent = (100 * c.contracted_verified).checked_div(c.functions);
            }
            if !json {
                println!(
                    "Proof coverage: {}% ({}/{} verified with explicit contracts), {} verified, {} trusted, {} unverified, {} failed, {} unsupported, {} total, {}/{} obligations proved",
                    c.coverage_percent.unwrap_or(0),
                    c.contracted_verified,
                    c.functions,
                    c.verified,
                    c.trusted,
                    c.unverified,
                    c.failed,
                    c.unsupported,
                    c.total_verified,
                    c.proved,
                    c.obligations
                );
            }
            if let Some(n) = self.minimum
                && (c.functions == 0 || c.contracted_verified * 100 < n * c.functions)
            {
                return Err(format!("proof coverage below {n}%"));
            }
        }
        if !self.api() {
            return Ok(());
        }
        if r.has_failures() {
            return Err("cannot approve API after verification failures".into());
        }
        let local;
        let bindings = if let Some(e) = exports {
            e
        } else {
            local = p
                .functions
                .iter()
                .filter(|f| f.exported || f.default)
                .map(|f| {
                    (if f.default { "default".to_owned() } else { f.name.clone() }, f.name.clone())
                })
                .collect();
            &local
        };
        if bindings.is_empty() {
            return Err("no public function exports found".into());
        }
        let mut current = Baseline { version: 2, exports: BTreeMap::new() };
        for (name, target) in bindings {
            let f = p
                .functions
                .iter()
                .find(|f| &f.name == target)
                .ok_or("missing exported function")?;
            if !meaningful(f)
                || !r.functions.iter().any(|e| {
                    &e.name == target && e.status == FunctionStatus::Verified && feasible(e)
                })
            {
                return Err(format!("public export {name} requires a verified explicit contract"));
            }
            let mut contract = Contract::new(f);
            contract.axioms.clone_from(&q.functions[target].axioms);
            current.exports.insert(name.clone(), contract);
        }
        if let Some(path) = &self.check {
            let bytes = std::fs::read(path).map_err(|e| e.to_string())?;
            let old: Baseline = serde_json::from_slice(&bytes).map_err(|e| e.to_string())?;
            if !matches!(old.version, 1 | 2) || old.exports.is_empty() {
                return Err("invalid proof API baseline".into());
            }
            let mut changes = Vec::new();
            for (name, a) in old.exports {
                let Some(b) = current.exports.get(&name) else {
                    changes.push(format!("{name}: removed export"));
                    continue;
                };
                for axiom in &b.axioms {
                    if !a.axioms.contains(axiom) {
                        changes.push(format!("{name}: new axiom {axiom}"));
                    }
                }
                if a.signature != b.signature {
                    changes.push(format!("{name}: signature or arithmetic changed"));
                    continue;
                }
                let linear =
                    a.arithmetic == Arithmetic::Kernel && b.arithmetic == Arithmetic::Kernel;
                if !implies(&a.requires, &b.requires, linear) {
                    changes.push(format!("{name}: stronger or incompatible preconditions"));
                }
                if !implies(&b.ensures, &a.ensures, linear) {
                    changes.push(format!("{name}: weaker or incompatible postconditions"));
                }
                if a.signals != b.signals
                    || a.collection != b.collection
                    || a.total && !b.total
                    || a.no_throw && !b.no_throw
                    || a.never_panics && !b.never_panics
                {
                    changes.push(format!(
                        "{name}: exceptional, collection or termination guarantees changed"
                    ));
                }
            }
            if !changes.is_empty() {
                return Err(changes.join("\n"));
            }
        }
        if let Some(path) = &self.save {
            let bytes = serde_json::to_vec_pretty(&current).map_err(|e| e.to_string())?;
            std::fs::File::create_new(path)
                .and_then(|mut file| file.write_all(&bytes))
                .map_err(|e| format!("cannot create API baseline {path}: {e}"))?;
        }
        eprintln!("Verified {} public function exports", bindings.len());
        Ok(())
    }
}
