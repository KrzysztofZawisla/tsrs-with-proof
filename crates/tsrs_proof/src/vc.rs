//! Verification-condition generation and gradual verification.

use std::collections::{BTreeMap, BTreeSet};

use serde::{Deserialize, Serialize};

use crate::core::{CoreError, CoreReport, verify_function_core};
use crate::ir::{
    BoolExpr, CmpOp, Expr, Function, NumExpr, Program, ScalarLiteral, SourceSpan, Stmt, StringExpr,
    Type,
};
use crate::kernel::{Formula, Lin, Proof, Rat, prove_checked_term, validate_formula};

/// Upper bound for certificate JSON accepted from disk or untrusted input.
pub const MAX_CERTIFICATE_JSON_BYTES: usize = 8 * 1024 * 1024;

fn check_certificate_json_size(json: &str, kind: &str) -> Result<(), String> {
    if json.len() > MAX_CERTIFICATE_JSON_BYTES {
        return Err(format!(
            "cannot parse {kind}: input exceeds {MAX_CERTIFICATE_JSON_BYTES} bytes"
        ));
    }
    Ok(())
}

/// How much of a program is verified.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Mode {
    Off,
    Gradual,
    Strict,
}

impl Mode {
    pub fn parse(value: &str) -> Option<Mode> {
        match value {
            "off" => Some(Mode::Off),
            "gradual" => Some(Mode::Gradual),
            "strict" => Some(Mode::Strict),
            _ => None,
        }
    }
}

/// The result of verifying one function.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum FunctionStatus {
    Verified,
    Trusted,
    Unverified,
    Failed,
    Unsupported,
}

/// A proof obligation produced by symbolic execution.
#[derive(Clone, Debug)]
pub struct Obligation {
    pub name: String,
    pub context: Vec<Formula>,
    pub goal: Formula,
    pub span: SourceSpan,
    pub clause_span: Option<SourceSpan>,
    pub clause_module_path: Option<String>,
}

/// A checked obligation, for reports.
#[derive(Clone, Debug, Serialize)]
pub struct ObligationReport {
    pub name: String,
    pub line: u32,
    pub column: u32,
    pub span: SourceSpan,
    pub clause_span: Option<SourceSpan>,
    pub clause_module_path: Option<String>,
    pub goal: String,
    pub context: Vec<String>,
    pub proved: bool,
    pub error: Option<String>,
}

/// One obligation with its checked proof term.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ObligationCertificate {
    pub name: String,
    pub line: u32,
    pub column: u32,
    pub span: SourceSpan,
    pub clause_span: Option<SourceSpan>,
    #[serde(default)]
    pub clause_module_path: Option<String>,
    pub context: Vec<Formula>,
    pub goal: Formula,
    pub proof: Proof,
}

#[derive(Clone, Debug)]
struct ObligationTemplate {
    name: String,
    line: u32,
    column: u32,
    span: SourceSpan,
    clause_span: Option<SourceSpan>,
    clause_module_path: Option<String>,
    context: Vec<Formula>,
    goal: Formula,
}

/// A replayable certificate for one verified function.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct FunctionCertificate {
    pub function: String,
    pub function_ir: Function,
    #[serde(default)]
    pub recursive_dependencies: Vec<String>,
    pub mode: Mode,
    pub obligations: Vec<ObligationCertificate>,
    pub trusted_dependencies: Vec<String>,
    pub trusted_function_irs: Vec<Function>,
    pub dependencies: Vec<FunctionCertificate>,
}

impl FunctionCertificate {
    /// Serialize the certificate to JSON for persistence.
    pub fn to_json(&self) -> Result<String, String> {
        serde_json::to_string(self)
            .map_err(|error| format!("cannot serialize certificate: {error}"))
    }

    /// Parse a persisted JSON certificate. Replay validation is still required.
    pub fn from_json(json: &str) -> Result<FunctionCertificate, String> {
        check_certificate_json_size(json, "certificate")?;
        serde_json::from_str(json).map_err(|error| format!("cannot parse certificate: {error}"))
    }
}

/// Serialize a list of certificates for a program.
pub fn certificates_to_json(certificates: &[FunctionCertificate]) -> Result<String, String> {
    serde_json::to_string(certificates)
        .map_err(|error| format!("cannot serialize certificates: {error}"))
}

/// Parse a persisted list of certificates. Replay validation is still required.
pub fn certificates_from_json(json: &str) -> Result<Vec<FunctionCertificate>, String> {
    check_certificate_json_size(json, "certificates")?;
    serde_json::from_str(json).map_err(|error| format!("cannot parse certificates: {error}"))
}

/// A dependency-free per-function certificate used by [`ProgramCertificate`].
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct FlatFunctionCertificate {
    pub function: String,
    pub function_ir: Function,
    #[serde(default)]
    pub recursive_dependencies: Vec<String>,
    pub mode: Mode,
    pub obligations: Vec<ObligationCertificate>,
    pub trusted_dependencies: Vec<String>,
    pub trusted_function_irs: Vec<Function>,
    pub dependency_names: Vec<String>,
}

/// A flat, shared-dependency-deduplicated set of certificates for one program.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct ProgramCertificate {
    pub functions: Vec<FlatFunctionCertificate>,
}

impl ProgramCertificate {
    /// Flatten function certificates (with their dependency trees) into one
    /// certificate per function, eliminating shared subgraphs.
    pub fn from_certificates(certificates: Vec<FunctionCertificate>) -> ProgramCertificate {
        let mut functions = BTreeMap::new();
        for certificate in certificates {
            flatten_certificate(certificate, &mut functions);
        }
        ProgramCertificate { functions: functions.into_values().collect() }
    }

    pub fn contains(&self, function: &str) -> bool {
        self.functions.iter().any(|certificate| certificate.function == function)
    }

    pub fn to_json(&self) -> Result<String, String> {
        serde_json::to_string(self)
            .map_err(|error| format!("cannot serialize program certificate: {error}"))
    }

    pub fn from_json(json: &str) -> Result<ProgramCertificate, String> {
        check_certificate_json_size(json, "program certificate")?;
        serde_json::from_str(json)
            .map_err(|error| format!("cannot parse program certificate: {error}"))
    }

    /// Replay every stored certificate against the current program and mode.
    pub fn replay_all(&self, program: &Program, mode: Mode) -> Result<(), String> {
        let mut map = BTreeMap::new();
        for certificate in &self.functions {
            if map.insert(certificate.function.as_str(), certificate).is_some() {
                return Err(format!("duplicate certificate for {}", certificate.function));
            }
            if function_named(program, &certificate.function).is_none() {
                return Err(format!("certificate for unknown function {}", certificate.function));
            }
        }
        let mut visiting = BTreeSet::new();
        let mut done = BTreeSet::new();
        for certificate in &self.functions {
            replay_flat_certificate(certificate, program, mode, &map, &mut visiting, &mut done)?;
        }
        Ok(())
    }
}

fn flatten_certificate(
    certificate: FunctionCertificate,
    functions: &mut BTreeMap<String, FlatFunctionCertificate>,
) {
    let dependency_names =
        certificate.dependencies.iter().map(|dependency| dependency.function.clone()).collect();
    for dependency in certificate.dependencies {
        flatten_certificate(dependency, functions);
    }
    functions.entry(certificate.function.clone()).or_insert(FlatFunctionCertificate {
        function: certificate.function,
        function_ir: certificate.function_ir,
        recursive_dependencies: certificate.recursive_dependencies,
        mode: certificate.mode,
        obligations: certificate.obligations,
        trusted_dependencies: certificate.trusted_dependencies,
        trusted_function_irs: certificate.trusted_function_irs,
        dependency_names,
    });
}

fn replay_flat_certificate(
    certificate: &FlatFunctionCertificate,
    program: &Program,
    mode: Mode,
    map: &BTreeMap<&str, &FlatFunctionCertificate>,
    visiting: &mut BTreeSet<String>,
    done: &mut BTreeSet<String>,
) -> Result<(), String> {
    if done.contains(&certificate.function) {
        return Ok(());
    }
    if !visiting.insert(certificate.function.clone()) {
        return Err(format!("dependency cycle in certificates at {}", certificate.function));
    }
    let function = function_named(program, &certificate.function)
        .ok_or_else(|| format!("certificate for unknown function {}", certificate.function))?;
    let dependency_names = check_certificate_own(
        function,
        program,
        mode,
        &certificate.function,
        &certificate.function_ir,
        certificate.mode,
        &certificate.obligations,
        &certificate.trusted_dependencies,
        &certificate.trusted_function_irs,
        &certificate.recursive_dependencies,
        &certificate.dependency_names,
    )?;
    for dependency in &certificate.recursive_dependencies {
        if !map.contains_key(dependency.as_str()) {
            return Err(format!("missing certificate for recursive dependency {dependency}"));
        }
    }
    for dependency in dependency_names {
        let nested = map
            .get(dependency.as_str())
            .ok_or_else(|| format!("missing certificate for dependency {dependency}"))?;
        replay_flat_certificate(nested, program, mode, map, visiting, done)?;
    }
    visiting.remove(&certificate.function);
    done.insert(certificate.function.clone());
    Ok(())
}

/// The verification report for one function.
#[derive(Clone, Debug, Serialize)]
pub struct FunctionReport {
    pub name: String,
    pub module_path: Option<String>,
    pub source_name: Option<String>,
    pub source_hash: Option<String>,
    pub span: SourceSpan,
    pub status: FunctionStatus,
    pub obligations: Vec<ObligationReport>,
    pub axioms: Vec<String>,
    pub warnings: Vec<String>,
    pub errors: Vec<String>,
}

/// The verification report for a program.
#[derive(Clone, Debug, Serialize)]
pub struct ProgramReport {
    pub mode: Mode,
    pub functions: Vec<FunctionReport>,
    pub core: Vec<CoreReport>,
}

impl ProgramReport {
    pub fn verified_count(&self) -> usize {
        self.functions.iter().filter(|function| function.status == FunctionStatus::Verified).count()
    }

    pub fn trusted_count(&self) -> usize {
        self.functions.iter().filter(|function| function.status == FunctionStatus::Trusted).count()
    }

    pub fn unverified_count(&self) -> usize {
        self.functions
            .iter()
            .filter(|function| function.status == FunctionStatus::Unverified)
            .count()
    }

    pub fn failed_count(&self) -> usize {
        self.functions
            .iter()
            .filter(|function| {
                matches!(function.status, FunctionStatus::Failed | FunctionStatus::Unsupported)
            })
            .count()
    }

    pub fn has_failures(&self) -> bool {
        self.failed_count() > 0
    }
}

#[derive(Clone, Debug, Default)]
struct State {
    nums: BTreeMap<String, NumExpr>,
    bools: BTreeMap<String, BoolExpr>,
    arrays: BTreeMap<String, Vec<NumExpr>>,
    bool_arrays: BTreeMap<String, Vec<BoolExpr>>,
    string_arrays: BTreeMap<String, Vec<StringExpr>>,
    records: BTreeMap<String, BTreeMap<String, (Expr, Type)>>,
    strings: BTreeMap<String, String>,
    symbolic_strings: BTreeMap<String, String>,
    types: BTreeMap<String, Type>,
}

impl State {
    fn insert_num(&mut self, name: String, value: NumExpr) {
        self.types.insert(name.clone(), Type::Number);
        self.nums.insert(name, value);
    }

    fn insert_bool(&mut self, name: String, value: BoolExpr) {
        self.types.insert(name.clone(), Type::Boolean);
        self.bools.insert(name, value);
    }

    fn insert_array(&mut self, name: String, value: Vec<NumExpr>) {
        self.types.insert(name.clone(), Type::NumberArray);
        self.arrays.insert(name, value);
    }

    fn insert_bool_array(&mut self, name: String, value: Vec<BoolExpr>) {
        self.types.insert(name.clone(), Type::BooleanArray);
        self.bool_arrays.insert(name, value);
    }

    fn insert_string_array(&mut self, name: String, value: Vec<StringExpr>) {
        self.types.insert(name.clone(), Type::StringArray);
        self.string_arrays.insert(name, value);
    }

    fn insert_record(&mut self, name: String, fields: BTreeMap<String, (Expr, Type)>) {
        self.types.insert(name.clone(), Type::Record);
        self.records.insert(name, fields);
    }

    fn insert_string(&mut self, name: String, value: String) {
        self.types.insert(name.clone(), Type::String);
        self.symbolic_strings.remove(&name);
        self.strings.insert(name, value);
    }

    fn insert_symbolic_string(&mut self, name: String, origin: String) {
        self.types.insert(name.clone(), Type::String);
        self.strings.remove(&name);
        self.symbolic_strings.insert(name, origin);
    }

    fn array_of(&self, name: &str) -> Option<&Vec<NumExpr>> {
        self.arrays.get(name)
    }

    fn bool_array_of(&self, name: &str) -> Option<&Vec<BoolExpr>> {
        self.bool_arrays.get(name)
    }

    fn string_array_of(&self, name: &str) -> Option<&Vec<StringExpr>> {
        self.string_arrays.get(name)
    }

    fn record_of(&self, name: &str) -> Option<&BTreeMap<String, (Expr, Type)>> {
        self.records.get(name)
    }

    fn string_of(&self, name: &str) -> Option<&String> {
        self.strings.get(name)
    }

    fn type_of(&self, name: &str) -> Option<Type> {
        self.types.get(name).copied()
    }
}

#[derive(Clone, Debug)]
struct Path {
    state: State,
    cond: Vec<Formula>,
    flow: Flow,
    return_value: Option<Expr>,
    return_span: Option<SourceSpan>,
    thrown_value: Option<Expr>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Flow {
    Normal,
    Break,
    Continue,
    Throw(Type),
    Jump { depth: usize, breaking: bool },
    Return,
}

enum ForOfSource {
    Number(NumExpr),
    Boolean(BoolExpr),
    String(String),
}

struct VcContext<'a> {
    program: &'a Program,
    function: &'a Function,
    mode: Mode,
    obligations: Vec<Obligation>,
    axioms: Vec<String>,
    warnings: Vec<String>,
    errors: Vec<String>,
    counter: usize,
    check_panics: bool,
    total: bool,
    never_panics: bool,
    no_throw: bool,
    old_nums: BTreeMap<String, NumExpr>,
    old_bools: BTreeMap<String, BoolExpr>,
    try_depth: usize,
    exceptional_exits: Vec<Path>,
    decreases_entry: Option<Lin>,
}

impl<'a> VcContext<'a> {
    fn new(program: &'a Program, function: &'a Function, mode: Mode) -> VcContext<'a> {
        VcContext {
            program,
            function,
            mode,
            obligations: Vec::new(),
            axioms: Vec::new(),
            warnings: Vec::new(),
            errors: Vec::new(),
            counter: 0,
            check_panics: function.total || function.never_panics,
            total: function.total,
            never_panics: function.never_panics,
            no_throw: function.no_throw,
            old_nums: BTreeMap::new(),
            old_bools: BTreeMap::new(),
            try_depth: 0,
            exceptional_exits: Vec::new(),
            decreases_entry: None,
        }
    }

    fn fresh(&mut self, prefix: &str) -> String {
        self.counter += 1;
        // Internal names must never collide with a source identifier, so use
        // a `#` that cannot appear in a TypeScript identifier.
        format!("#{prefix}_{}", self.counter)
    }

    fn add_obligation(&mut self, name: &str, context: &[Formula], goal: Formula, span: SourceSpan) {
        self.add_obligation_with_clause(name, context, goal, span, None, None);
    }

    fn add_obligation_with_clause(
        &mut self,
        name: &str,
        context: &[Formula],
        goal: Formula,
        span: SourceSpan,
        clause_span: Option<SourceSpan>,
        clause_module_path: Option<String>,
    ) {
        self.obligations.push(Obligation {
            name: name.to_owned(),
            context: context.to_vec(),
            goal,
            span,
            clause_span,
            clause_module_path,
        });
    }

    fn add_axiom(&mut self, axiom: String) {
        self.axioms.push(axiom);
    }

    fn add_warning(&mut self, warning: String) {
        self.warnings.push(warning);
    }
}

/// Verify a whole program.
pub fn verify_program(program: &Program, mode: Mode) -> ProgramReport {
    verify_program_inner(program, mode, None)
}

/// Verify a program using a content-addressed certificate cache. Functions
/// with a valid cached certificate skip proof search.
pub fn verify_program_with_cache(
    program: &Program,
    mode: Mode,
    cache: &crate::cache::CertificateCache,
) -> ProgramReport {
    verify_program_inner(program, mode, Some(cache))
}

fn verify_program_inner(
    program: &Program,
    mode: Mode,
    cache: Option<&crate::cache::CertificateCache>,
) -> ProgramReport {
    let mut reports = crate::quality::parallel(&program.functions, |function| {
        verify_function_inner(function, program, mode, None, None, true, cache)
    });
    let mut core_reports = Vec::new();
    if mode != Mode::Off {
        for (index, function) in program.functions.iter().enumerate() {
            if function.trusted || function.arithmetic != crate::ir::Arithmetic::Kernel {
                continue;
            }
            match verify_function_core(function) {
                Ok(report) => core_reports.push(report),
                Err(CoreError::Unsupported(_)) => {}
                Err(CoreError::Failed(error)) => {
                    reports[index].status = FunctionStatus::Failed;
                    reports[index].errors.push(format!("core: {error}"));
                }
            }
        }
    }
    let calls: Vec<BTreeSet<String>> =
        program.functions.iter().map(|function| collect_calls(&function.body)).collect();
    let mut failed: BTreeSet<String> = reports
        .iter()
        .filter(|report| {
            matches!(report.status, FunctionStatus::Failed | FunctionStatus::Unsupported)
        })
        .map(|report| report.name.clone())
        .collect();
    loop {
        let mut changed = false;
        for (index, report) in reports.iter_mut().enumerate() {
            if report.status != FunctionStatus::Verified {
                continue;
            }
            let Some(dependency) = calls[index].iter().find(|name| failed.contains(*name)) else {
                continue;
            };
            report.status = FunctionStatus::Failed;
            report.errors.push(format!("depends on failed function {dependency}"));
            failed.insert(report.name.clone());
            changed = true;
        }
        if !changed {
            break;
        }
    }
    // A caller cannot recover feasibility from a callee whose contract was
    // only established on contradictory paths, even in gradual mode.
    let mut uncertain: BTreeSet<_> =
        reports.iter().filter(|e| !crate::quality::feasible(e)).map(|e| e.name.clone()).collect();
    loop {
        let previous = uncertain.len();
        for (report, deps) in reports.iter_mut().zip(&calls) {
            if report.status == FunctionStatus::Verified
                && !uncertain.contains(&report.name)
                && let Some(dep) = deps.iter().find(|d| uncertain.contains(*d))
            {
                report.warnings.push(format!("inconclusive dependency {dep}"));
                uncertain.insert(report.name.clone());
            }
        }
        if uncertain.len() == previous {
            break;
        }
    }
    ProgramReport { mode, functions: reports, core: core_reports }
}

/// Verify one function.
pub fn verify_function(function: &Function, program: &Program, mode: Mode) -> FunctionReport {
    verify_function_inner(function, program, mode, None, None, true, None)
}

fn verify_function_inner(
    function: &Function,
    program: &Program,
    mode: Mode,
    certificate_out: Option<&mut Option<FunctionCertificate>>,
    mut template_out: Option<&mut Vec<ObligationTemplate>>,
    prove: bool,
    cache: Option<&crate::cache::CertificateCache>,
) -> FunctionReport {
    if mode == Mode::Off {
        return FunctionReport {
            name: function.name.clone(),
            module_path: function.module_path.clone(),
            source_name: function.source_name.clone(),
            source_hash: function.source_hash.clone(),
            span: function.span,
            status: FunctionStatus::Unverified,
            obligations: Vec::new(),
            axioms: Vec::new(),
            warnings: Vec::new(),
            errors: Vec::new(),
        };
    }
    if function.trusted {
        let mut axioms = Vec::new();
        for requires in &function.requires {
            axioms.push(format!("trusted {} requires: {requires:?}", function.name));
        }
        for ensures in &function.ensures {
            axioms.push(format!("trusted {} ensures: {ensures:?}", function.name));
        }
        return FunctionReport {
            name: function.name.clone(),
            module_path: function.module_path.clone(),
            source_name: function.source_name.clone(),
            source_hash: function.source_hash.clone(),
            span: function.span,
            status: FunctionStatus::Trusted,
            obligations: Vec::new(),
            axioms,
            warnings: Vec::new(),
            errors: Vec::new(),
        };
    }
    if function.arithmetic != crate::ir::Arithmetic::Kernel {
        return crate::smt::verify(function);
    }
    let declared = is_declared(function);
    if !declared {
        if mode == Mode::Strict {
            return FunctionReport {
                name: function.name.clone(),
                module_path: function.module_path.clone(),
                source_name: function.source_name.clone(),
                source_hash: function.source_hash.clone(),
                span: function.span,
                status: FunctionStatus::Failed,
                obligations: Vec::new(),
                axioms: Vec::new(),
                warnings: Vec::new(),
                errors: vec!["function is not verified or trusted".to_owned()],
            };
        }
        return FunctionReport {
            name: function.name.clone(),
            module_path: function.module_path.clone(),
            source_name: function.source_name.clone(),
            source_hash: function.source_hash.clone(),
            span: function.span,
            status: FunctionStatus::Unverified,
            obligations: Vec::new(),
            axioms: Vec::new(),
            warnings: Vec::new(),
            errors: Vec::new(),
        };
    }
    if function.return_type == Type::Void && !function.ensures.is_empty() {
        return FunctionReport {
            name: function.name.clone(),
            module_path: function.module_path.clone(),
            source_name: function.source_name.clone(),
            source_hash: function.source_hash.clone(),
            span: function.span,
            status: FunctionStatus::Unsupported,
            obligations: Vec::new(),
            axioms: Vec::new(),
            warnings: Vec::new(),
            errors: vec!["ensures on void functions is not supported".to_owned()],
        };
    }
    if is_recursive(program, function) && function.decreases.is_none() {
        return FunctionReport {
            name: function.name.clone(),
            module_path: function.module_path.clone(),
            source_name: function.source_name.clone(),
            source_hash: function.source_hash.clone(),
            span: function.span,
            status: FunctionStatus::Failed,
            obligations: Vec::new(),
            axioms: Vec::new(),
            warnings: Vec::new(),
            errors: vec![format!(
                "recursive function {} is not supported without a function-level @decreases",
                function.name
            )],
        };
    }
    let mut ctx = VcContext::new(program, function, mode);
    let mut state = State::default();
    for param in &function.params {
        match param.ty {
            Type::Number => {
                let value = NumExpr::Var(param.name.clone());
                state.insert_num(param.name.clone(), value.clone());
                ctx.old_nums.insert(param.name.clone(), value);
            }
            Type::Boolean => {
                let value = BoolExpr::Var(param.name.clone());
                state.insert_bool(param.name.clone(), value.clone());
                ctx.old_bools.insert(param.name.clone(), value);
            }
            Type::Void => {
                return FunctionReport {
                    name: function.name.clone(),
                    module_path: function.module_path.clone(),
                    source_name: function.source_name.clone(),
                    source_hash: function.source_hash.clone(),
                    span: function.span,
                    status: FunctionStatus::Unsupported,
                    obligations: Vec::new(),
                    axioms: Vec::new(),
                    warnings: Vec::new(),
                    errors: vec!["void parameters are not supported".to_owned()],
                };
            }
            Type::NumberArray => {
                return FunctionReport {
                    name: function.name.clone(),
                    module_path: function.module_path.clone(),
                    source_name: function.source_name.clone(),
                    source_hash: function.source_hash.clone(),
                    span: function.span,
                    status: FunctionStatus::Unsupported,
                    obligations: Vec::new(),
                    axioms: Vec::new(),
                    warnings: Vec::new(),
                    errors: vec!["array parameters are not supported".to_owned()],
                };
            }
            Type::StringArray => {
                return FunctionReport {
                    name: function.name.clone(),
                    module_path: function.module_path.clone(),
                    source_name: function.source_name.clone(),
                    source_hash: function.source_hash.clone(),
                    span: function.span,
                    status: FunctionStatus::Unsupported,
                    obligations: Vec::new(),
                    axioms: Vec::new(),
                    warnings: Vec::new(),
                    errors: vec!["string array parameters are not supported".to_owned()],
                };
            }
            Type::BooleanArray => {
                return FunctionReport {
                    name: function.name.clone(),
                    module_path: function.module_path.clone(),
                    source_name: function.source_name.clone(),
                    source_hash: function.source_hash.clone(),
                    span: function.span,
                    status: FunctionStatus::Unsupported,
                    obligations: Vec::new(),
                    axioms: Vec::new(),
                    warnings: Vec::new(),
                    errors: vec!["boolean array parameters are not supported".to_owned()],
                };
            }
            Type::Record => {
                return FunctionReport {
                    name: function.name.clone(),
                    module_path: function.module_path.clone(),
                    source_name: function.source_name.clone(),
                    source_hash: function.source_hash.clone(),
                    span: function.span,
                    status: FunctionStatus::Unsupported,
                    obligations: Vec::new(),
                    axioms: Vec::new(),
                    warnings: Vec::new(),
                    errors: vec!["record parameters are not supported".to_owned()],
                };
            }
            Type::String => {
                state.insert_symbolic_string(param.name.clone(), param.name.clone());
            }
        }
    }
    for name in [
        "Math.PI",
        "Math.E",
        "Math.SQRT2",
        "Math.SQRT1_2",
        "Math.LN2",
        "Math.LN10",
        "Math.LOG2E",
        "Math.LOG10E",
    ] {
        state.insert_num(name.to_owned(), NumExpr::Var(name.to_owned()));
    }
    let mut cond = vec![
        Formula::lt(Lin::constant(Rat::from_i128(3)), Lin::var("Math.PI")),
        Formula::lt(Lin::var("Math.PI"), Lin::constant(Rat::from_i128(4))),
        Formula::lt(Lin::constant(Rat::from_i128(2)), Lin::var("Math.E")),
        Formula::lt(Lin::var("Math.E"), Lin::constant(Rat::from_i128(3))),
        Formula::lt(Lin::constant(Rat::from_i128(1)), Lin::var("Math.SQRT2")),
        Formula::lt(Lin::var("Math.SQRT2"), Lin::constant(Rat::from_i128(2))),
        Formula::lt(Lin::constant(Rat::from_i128(0)), Lin::var("Math.SQRT1_2")),
        Formula::lt(Lin::var("Math.SQRT1_2"), Lin::constant(Rat::from_i128(1))),
        Formula::lt(Lin::constant(Rat::from_i128(0)), Lin::var("Math.LN2")),
        Formula::lt(Lin::var("Math.LN2"), Lin::constant(Rat::from_i128(1))),
        Formula::lt(Lin::constant(Rat::from_i128(2)), Lin::var("Math.LN10")),
        Formula::lt(Lin::var("Math.LN10"), Lin::constant(Rat::from_i128(3))),
        Formula::lt(Lin::constant(Rat::from_i128(1)), Lin::var("Math.LOG2E")),
        Formula::lt(Lin::var("Math.LOG2E"), Lin::constant(Rat::from_i128(2))),
        Formula::lt(Lin::constant(Rat::from_i128(0)), Lin::var("Math.LOG10E")),
        Formula::lt(Lin::var("Math.LOG10E"), Lin::constant(Rat::from_i128(1))),
    ];
    for param in &function.params {
        if param.ty == Type::String {
            cond.push(Formula::le(Lin::zero(), Lin::var(&format!("#length:{}", param.name))));
        }
    }
    for requires in &function.requires {
        match requires.to_formula() {
            Ok(formula) => cond.push(formula),
            Err(error) => {
                return FunctionReport {
                    name: function.name.clone(),
                    module_path: function.module_path.clone(),
                    source_name: function.source_name.clone(),
                    source_hash: function.source_hash.clone(),
                    span: function.span,
                    status: FunctionStatus::Failed,
                    obligations: Vec::new(),
                    axioms: Vec::new(),
                    warnings: Vec::new(),
                    errors: vec![format!("invalid requires clause: {error}")],
                };
            }
        }
    }
    if !function.requires.is_empty() && crate::kernel::prove_checked(&cond, &Formula::False).is_ok()
    {
        let msg = "vacuous proof: inconsistent entry assumptions".to_owned();
        if mode == Mode::Strict {
            ctx.errors.push(msg.clone());
        }
        ctx.add_warning(msg);
    }
    // An impossible normal exit can be intentional (always throwing).
    // Report it separately from contradictory entry assumptions.
    if !function.ensures.is_empty()
        && let Ok(posts) =
            function.ensures.iter().map(BoolExpr::to_formula).collect::<Result<Vec<_>, _>>()
        && crate::kernel::prove_checked(&posts, &Formula::False).is_ok()
    {
        ctx.add_warning("inconsistent postconditions exclude every normal return".into());
    }
    if let Some(decreases) = function.decreases.clone() {
        match eval_num(&decreases, &state, &mut cond, &mut ctx) {
            Ok(entry) => match entry.to_lin() {
                Ok(entry_lin) => {
                    ctx.decreases_entry = Some(entry_lin.clone());
                    if is_recursive(program, function) {
                        let clause_span = function.decreases_span;
                        ctx.add_obligation_with_clause(
                            "function-measure-nonnegative",
                            cond.as_slice(),
                            Formula::le(Lin::zero(), entry_lin),
                            clause_span.unwrap_or(function.span),
                            clause_span,
                            clause_span.and_then(|_| function.module_path.clone()),
                        );
                    }
                }
                Err(error) => {
                    ctx.errors.push(format!("invalid function @decreases: {error}"));
                }
            },
            Err(error) => {
                ctx.errors.push(format!("invalid function @decreases: {error}"));
            }
        }
    }
    let initial = vec![Path {
        state,
        cond,
        flow: Flow::Normal,
        return_value: None,
        return_span: None,
        thrown_value: None,
    }];
    let fallthrough = match process_stmts(&function.body, initial, &mut ctx) {
        Ok(paths) => paths,
        Err(error) => {
            ctx.errors.push(error);
            Vec::new()
        }
    };
    if fallthrough
        .iter()
        .any(|path| matches!(path.flow, Flow::Break | Flow::Continue | Flow::Jump { .. }))
    {
        ctx.errors.push("break/continue outside a loop".to_owned());
    }
    if function.return_type != Type::Void
        && fallthrough.iter().any(|path| path.flow == Flow::Normal)
    {
        ctx.errors.push("missing return on some path".to_owned());
    }
    for path in &fallthrough {
        if path.flow == Flow::Return
            && let Err(error) = add_ensures_obligations(path, &mut ctx)
        {
            ctx.errors.push(error);
        }
    }
    if !function.signals.is_empty() {
        for path in &fallthrough {
            if matches!(path.flow, Flow::Throw(_)) {
                if let Some(Expr::Num(payload)) = &path.thrown_value {
                    if let Err(error) = check_signals(&mut ctx, payload, &path.cond, function.span)
                    {
                        ctx.errors.push(error);
                    }
                } else {
                    ctx.errors.push("@signals requires numeric thrown values".to_owned());
                }
            }
        }
    }
    if function.no_throw {
        for path in &fallthrough {
            if matches!(path.flow, Flow::Throw(_)) {
                ctx.add_obligation("no-throw", path.cond.as_slice(), Formula::False, function.span);
            }
        }
    }
    if prove
        && ctx.errors.is_empty()
        && let Some(cache) = cache
        && let Ok(Some(certificate)) = cache.load(function, program, mode)
    {
        if let Some(out) = template_out.as_mut() {
            for obligation in &ctx.obligations {
                out.push(ObligationTemplate {
                    name: obligation.name.clone(),
                    line: obligation.span.line,
                    column: obligation.span.column,
                    span: obligation.span,
                    clause_span: obligation.clause_span,
                    clause_module_path: obligation.clause_module_path.clone(),
                    context: obligation.context.clone(),
                    goal: obligation.goal.clone(),
                });
            }
        }
        if let Some(out) = certificate_out {
            *out = Some(certificate);
        }
        let obligation_reports = ctx
            .obligations
            .iter()
            .map(|obligation| ObligationReport {
                name: obligation.name.clone(),
                line: obligation.span.line,
                column: obligation.span.column,
                span: obligation.span,
                clause_span: obligation.clause_span,
                clause_module_path: obligation.clause_module_path.clone(),
                goal: obligation.goal.to_string(),
                context: obligation.context.iter().map(ToString::to_string).collect(),
                proved: true,
                error: None,
            })
            .collect();
        return FunctionReport {
            name: function.name.clone(),
            module_path: function.module_path.clone(),
            source_name: function.source_name.clone(),
            source_hash: function.source_hash.clone(),
            span: function.span,
            status: FunctionStatus::Verified,
            obligations: obligation_reports,
            axioms: ctx.axioms,
            warnings: ctx.warnings,
            errors: ctx.errors,
        };
    }
    let mut obligation_reports = Vec::new();
    let want_certificate = certificate_out.is_some();
    let mut parallel_results =
        if prove && crate::quality::limits().jobs > 1 && ctx.obligations.len() > 1 {
            Some(
                crate::quality::parallel(&ctx.obligations, |o| {
                    prove_checked_term(&o.context, &o.goal).map_err(Box::new)
                })
                .into_iter(),
            )
        } else {
            None
        };
    let mut certificate_obligations = Vec::new();
    for obligation in &ctx.obligations {
        if let Some(out) = template_out.as_mut() {
            out.push(ObligationTemplate {
                name: obligation.name.clone(),
                line: obligation.span.line,
                column: obligation.span.column,
                span: obligation.span,
                clause_span: obligation.clause_span,
                clause_module_path: obligation.clause_module_path.clone(),
                context: obligation.context.clone(),
                goal: obligation.goal.clone(),
            });
        }
        if !prove {
            obligation_reports.push(ObligationReport {
                name: obligation.name.clone(),
                line: obligation.span.line,
                column: obligation.span.column,
                span: obligation.span,
                clause_span: obligation.clause_span,
                clause_module_path: obligation.clause_module_path.clone(),
                goal: obligation.goal.to_string(),
                context: obligation.context.iter().map(ToString::to_string).collect(),
                proved: false,
                error: None,
            });
            continue;
        }
        let result = match &mut parallel_results {
            Some(results) => results.next().expect("one result per obligation"),
            None => prove_checked_term(&obligation.context, &obligation.goal).map_err(Box::new),
        };
        let (proved, error) = match result {
            Ok((checked, proof)) if checked == obligation.goal => {
                if want_certificate {
                    certificate_obligations.push(ObligationCertificate {
                        name: obligation.name.clone(),
                        line: obligation.span.line,
                        column: obligation.span.column,
                        span: obligation.span,
                        clause_span: obligation.clause_span,
                        clause_module_path: obligation.clause_module_path.clone(),
                        context: obligation.context.clone(),
                        goal: obligation.goal.clone(),
                        proof,
                    });
                }
                (true, None)
            }
            Ok((checked, _)) => {
                (false, Some(format!("kernel checked a different formula: {checked:?}")))
            }
            Err(error) => (false, Some(error.to_string())),
        };
        if let Some(error) = &error {
            ctx.errors.push(format!("{}: {error}", obligation.name));
        }
        obligation_reports.push(ObligationReport {
            name: obligation.name.clone(),
            line: obligation.span.line,
            column: obligation.span.column,
            span: obligation.span,
            clause_span: obligation.clause_span,
            clause_module_path: obligation.clause_module_path.clone(),
            goal: obligation.goal.to_string(),
            context: obligation.context.iter().map(ToString::to_string).collect(),
            proved,
            error,
        });
    }
    let status =
        if ctx.errors.is_empty() { FunctionStatus::Verified } else { FunctionStatus::Failed };
    if let Some(out) = certificate_out
        && status == FunctionStatus::Verified
    {
        *out = Some(FunctionCertificate {
            function: function.name.clone(),
            function_ir: function.clone(),
            recursive_dependencies: Vec::new(),
            mode,
            obligations: certificate_obligations,
            trusted_dependencies: Vec::new(),
            trusted_function_irs: Vec::new(),
            dependencies: Vec::new(),
        });
    }
    FunctionReport {
        name: function.name.clone(),
        module_path: function.module_path.clone(),
        source_name: function.source_name.clone(),
        source_hash: function.source_hash.clone(),
        span: function.span,
        status,
        obligations: obligation_reports,
        axioms: ctx.axioms,
        warnings: ctx.warnings,
        errors: ctx.errors,
    }
}

fn function_named<'a>(program: &'a Program, name: &str) -> Option<&'a Function> {
    program.functions.iter().find(|candidate| candidate.name == name)
}

fn check_obligation_templates(
    function_name: &str,
    templates: &[ObligationTemplate],
    obligations: &[ObligationCertificate],
) -> Result<(), String> {
    if templates.len() != obligations.len() {
        return Err(format!(
            "certificate for {function_name} has {} obligations, regenerated obligations have {}",
            obligations.len(),
            templates.len()
        ));
    }
    for (index, (provided, regenerated)) in obligations.iter().zip(templates.iter()).enumerate() {
        if let Some(module_path) = &provided.clause_module_path
            && Some(module_path) != regenerated.clause_module_path.as_ref()
        {
            return Err(format!(
                "certificate obligation {} has a mismatched clause module path",
                regenerated.name
            ));
        }
        for formula in provided.context.iter().chain(regenerated.context.iter()) {
            validate_formula(formula).map_err(|error| {
                format!(
                    "certificate obligation {} has an invalid formula: {error}",
                    regenerated.name
                )
            })?;
        }
        validate_formula(&provided.goal).map_err(|error| {
            format!("certificate obligation {} has an invalid goal: {error}", regenerated.name)
        })?;
        validate_formula(&regenerated.goal).map_err(|error| {
            format!("certificate obligation {} has an invalid goal: {error}", regenerated.name)
        })?;
        if provided.name != regenerated.name
            || provided.span != regenerated.span
            || provided.line != regenerated.line
            || provided.column != regenerated.column
            || provided.clause_span != regenerated.clause_span
        {
            return Err(format!(
                "certificate obligation #{index} does not match the regenerated obligation"
            ));
        }
        if provided.context != regenerated.context || provided.goal != regenerated.goal {
            return Err(format!(
                "certificate obligation {} does not match the regenerated context or goal",
                regenerated.name
            ));
        }
        let conclusion =
            crate::kernel::check(&regenerated.context, &provided.proof).map_err(|error| {
                format!(
                    "certificate obligation {} rejected by the kernel: {error}",
                    regenerated.name
                )
            })?;
        if conclusion != regenerated.goal {
            return Err(format!(
                "certificate obligation {} proved {conclusion:?}, expected {:?}",
                regenerated.name, regenerated.goal
            ));
        }
    }
    Ok(())
}

fn regenerate_obligations(
    function: &Function,
    program: &Program,
    mode: Mode,
) -> Result<Vec<ObligationTemplate>, String> {
    if function.arithmetic != crate::ir::Arithmetic::Kernel {
        return Err("external solver verdicts have no kernel certificate".to_owned());
    }
    let mut templates = Vec::new();
    let report =
        verify_function_inner(function, program, mode, None, Some(&mut templates), false, None);
    if report.status != FunctionStatus::Verified {
        return Err(format!(
            "function {} does not regenerate as verified: {}",
            function.name,
            report.errors.join("; ")
        ));
    }
    Ok(templates)
}

pub(super) fn lean_obligations(
    function: &Function,
    program: &Program,
    mode: Mode,
) -> Result<Vec<Obligation>, String> {
    Ok(regenerate_obligations(function, program, mode)?
        .into_iter()
        .map(|o| Obligation {
            name: o.name,
            context: o.context,
            goal: o.goal,
            span: o.span,
            clause_span: o.clause_span,
            clause_module_path: o.clause_module_path,
        })
        .collect())
}

// Only the internal cache may relocate a proof. Public replay continues to
// require exact source provenance. The caller must still check every proof.
pub(crate) fn refresh_cached(
    program: &Program,
    mode: Mode,
    c: &mut FunctionCertificate,
) -> Result<bool, String> {
    let f = function_named(program, &c.function).ok_or("missing cached function")?;
    let mut moved = c.function_ir != *f;
    if moved {
        if crate::cache::semantic(f) != crate::cache::semantic(&c.function_ir) {
            return Err("changed IR".into());
        }
        c.function_ir = f.clone();
    }
    for t in &mut c.trusted_function_irs {
        let current = function_named(program, &t.name).ok_or("missing trusted dependency")?;
        if t == current {
            continue;
        }
        moved = true;
        if crate::cache::semantic(t) != crate::cache::semantic(current) {
            return Err("changed trusted dependency".into());
        }
        *t = current.clone();
    }
    for dep in &mut c.dependencies {
        moved |= refresh_cached(program, mode, dep)?;
    }
    if !moved {
        return Ok(false);
    }
    // A changed callee can move a clause even when the caller did not move.
    for (proof, new) in c.obligations.iter_mut().zip(regenerate_obligations(f, program, mode)?) {
        proof.line = new.line;
        proof.column = new.column;
        proof.span = new.span;
        proof.clause_span = new.clause_span;
    }
    Ok(true)
}

pub(crate) fn issue_certificate(
    function: &Function,
    program: &Program,
    mode: Mode,
) -> Result<FunctionCertificate, String> {
    if function.arithmetic != crate::ir::Arithmetic::Kernel {
        return Err(format!(
            "external SMT verdict for {} has no kernel certificate",
            function.name
        ));
    }
    let mut certificate = None;
    let report =
        verify_function_inner(function, program, mode, Some(&mut certificate), None, true, None);
    if report.status != FunctionStatus::Verified {
        return Err(format!(
            "function {} is not verified: {}",
            function.name,
            report.errors.join("; ")
        ));
    }
    let mut certificate =
        certificate.ok_or_else(|| format!("function {} produced no certificate", function.name))?;
    let mut trusted_dependencies = BTreeSet::new();
    let mut trusted_function_irs = Vec::new();
    let mut recursive_dependencies = Vec::new();
    let mut dependencies = Vec::new();
    for name in collect_calls(&function.body) {
        let Some(dependency) = function_named(program, &name) else {
            continue;
        };
        if is_recursive_call(program, &function.name, &name) {
            recursive_dependencies.push(name);
            continue;
        }
        if dependency.trusted {
            trusted_dependencies.insert(name);
            trusted_function_irs.push(dependency.clone());
        } else if is_declared(dependency) {
            dependencies.push(issue_certificate(dependency, program, mode)?);
        }
    }
    dependencies.sort_by(|left, right| left.function.cmp(&right.function));
    trusted_function_irs.sort_by(|left, right| left.name.cmp(&right.name));
    recursive_dependencies.sort();
    recursive_dependencies.dedup();
    certificate.trusted_dependencies = trusted_dependencies.into_iter().collect();
    certificate.trusted_function_irs = trusted_function_irs;
    certificate.recursive_dependencies = recursive_dependencies;
    certificate.dependencies = dependencies;
    Ok(certificate)
}

/// Verify one function and return a replayable certificate on success.
pub fn certificate_for_function(
    function: &Function,
    program: &Program,
    mode: Mode,
) -> Result<FunctionCertificate, String> {
    if function.arithmetic != crate::ir::Arithmetic::Kernel {
        return Err(format!(
            "external SMT verdict for {} has no kernel certificate",
            function.name
        ));
    }
    let report = verify_program(program, mode);
    let target = report
        .functions
        .iter()
        .find(|report| report.name == function.name)
        .ok_or_else(|| format!("function {} is not in the program", function.name))?;
    let program_function = function_named(program, &function.name)
        .ok_or_else(|| format!("function {} is not in the program", function.name))?;
    if *program_function != *function {
        return Err(format!("function {} does not match the program", function.name));
    }
    if target.status != FunctionStatus::Verified {
        return Err(format!(
            "function {} is not verified: {}",
            function.name,
            target.errors.join("; ")
        ));
    }
    issue_certificate(function, program, mode)
}

/// Regenerate a function's obligations without proof search and check the
/// certificate's proof terms and dependency certificates against them.
pub fn replay_certificate(
    function: &Function,
    program: &Program,
    mode: Mode,
    certificate: &FunctionCertificate,
) -> Result<(), String> {
    let dependency_names: Vec<String> =
        certificate.dependencies.iter().map(|dependency| dependency.function.clone()).collect();
    let declared_names = check_certificate_own(
        function,
        program,
        mode,
        &certificate.function,
        &certificate.function_ir,
        certificate.mode,
        &certificate.obligations,
        &certificate.trusted_dependencies,
        &certificate.trusted_function_irs,
        &certificate.recursive_dependencies,
        &dependency_names,
    )?;
    for name in &certificate.recursive_dependencies {
        if name != &function.name {
            return Err(format!(
                "mutual recursive dependency {name} for {} requires ProgramCertificate replay",
                function.name
            ));
        }
    }
    for name in declared_names {
        let dependency = function_named(program, &name)
            .ok_or_else(|| format!("missing dependency {name} in the program"))?;
        let dependency_certificate = certificate
            .dependencies
            .iter()
            .find(|candidate| candidate.function == name)
            .ok_or_else(|| format!("missing certificate for dependency {name}"))?;
        replay_certificate(dependency, program, mode, dependency_certificate)?;
    }
    Ok(())
}

fn clear_function_provenance(function: &mut Function) {
    function.module_path = None;
    function.source_name = None;
    function.source_hash = None;
}

fn function_fields_match(certificate: &Function, current: &Function) -> bool {
    let mut certificate = certificate.clone();
    let mut current = current.clone();
    clear_function_provenance(&mut certificate);
    clear_function_provenance(&mut current);
    certificate == current
}

fn check_certificate_provenance(certificate: &Function, current: &Function) -> Result<(), String> {
    if let Some(module_path) = &certificate.module_path
        && Some(module_path) != current.module_path.as_ref()
    {
        return Err(format!(
            "module path of certificate for {} does not match the program",
            current.name
        ));
    }
    if let Some(source_name) = &certificate.source_name
        && Some(source_name) != current.source_name.as_ref()
    {
        return Err(format!(
            "source name of certificate for {} does not match the function",
            current.name
        ));
    }
    if let Some(source_hash) = &certificate.source_hash
        && Some(source_hash) != current.source_hash.as_ref()
    {
        return Err(format!(
            "source hash of certificate for {} does not match the current source",
            current.name
        ));
    }
    Ok(())
}

fn trusted_irs_match(certificate: &[Function], current: &[Function]) -> Result<bool, String> {
    if certificate.len() != current.len() {
        return Ok(false);
    }
    for (certificate, current) in certificate.iter().zip(current) {
        check_certificate_provenance(certificate, current)?;
        if !function_fields_match(certificate, current) {
            return Ok(false);
        }
    }
    Ok(true)
}

#[expect(clippy::too_many_arguments, reason = "shared by nested and flat certificate replay")]
fn check_certificate_own(
    function: &Function,
    program: &Program,
    mode: Mode,
    certificate_function: &str,
    certificate_ir: &Function,
    certificate_mode: Mode,
    obligations: &[ObligationCertificate],
    certificate_trusted_dependencies: &[String],
    certificate_trusted_function_irs: &[Function],
    certificate_recursive_dependencies: &[String],
    dependency_names: &[String],
) -> Result<Vec<String>, String> {
    if certificate_function != function.name {
        return Err(format!(
            "certificate names function {}, expected {}",
            certificate_function, function.name
        ));
    }
    check_certificate_provenance(certificate_ir, function)?;
    if !function_fields_match(certificate_ir, function) {
        return Err(format!("certificate for {} has stale function IR", function.name));
    }
    let program_function = function_named(program, &function.name)
        .ok_or_else(|| format!("function {} is not in the program", function.name))?;
    if *program_function != *function {
        return Err(format!("function {} does not match the program", function.name));
    }
    if certificate_mode != mode {
        return Err(format!(
            "certificate for {} was issued in {:?} mode, replay requested {:?}",
            function.name, certificate_mode, mode
        ));
    }
    let templates = regenerate_obligations(function, program, mode)?;
    check_obligation_templates(&function.name, &templates, obligations)?;
    let mut trusted_dependencies = Vec::new();
    let mut trusted_function_irs = Vec::new();
    let mut declared_dependencies = Vec::new();
    let mut recursive_dependencies = Vec::new();
    for name in collect_calls(&function.body) {
        let Some(dependency) = function_named(program, &name) else {
            continue;
        };
        if is_recursive_call(program, &function.name, &name) {
            recursive_dependencies.push(name);
            continue;
        }
        if dependency.trusted {
            trusted_dependencies.push(name);
            trusted_function_irs.push(dependency.clone());
        } else if is_declared(dependency) {
            declared_dependencies.push(dependency);
        }
    }
    trusted_dependencies.sort();
    trusted_function_irs.sort_by(|left, right| left.name.cmp(&right.name));
    if certificate_trusted_dependencies != trusted_dependencies {
        return Err(format!(
            "trusted dependency assumptions of certificate for {} do not match the program",
            function.name
        ));
    }
    let trusted_irs_ok = match trusted_irs_match(
        certificate_trusted_function_irs,
        &trusted_function_irs,
    ) {
        Ok(matches) => matches,
        Err(error) => {
            return Err(format!(
                "trusted dependency contracts of certificate for {} do not match the program: {error}",
                function.name
            ));
        }
    };
    if !trusted_irs_ok {
        return Err(format!(
            "trusted dependency contracts of certificate for {} do not match the program",
            function.name
        ));
    }
    declared_dependencies.sort_by(|left, right| left.name.cmp(&right.name));
    recursive_dependencies.sort();
    recursive_dependencies.dedup();
    if certificate_recursive_dependencies != recursive_dependencies.as_slice() {
        return Err(format!(
            "recursive dependency assumptions of certificate for {} do not match the program",
            function.name
        ));
    }
    let expected_names: Vec<&str> =
        declared_dependencies.iter().map(|dependency| dependency.name.as_str()).collect();
    let mut provided_names: Vec<&str> = dependency_names.iter().map(String::as_str).collect();
    provided_names.sort_unstable();
    if expected_names != provided_names {
        return Err(format!(
            "dependency certificates of {} do not match the program",
            function.name
        ));
    }
    Ok(declared_dependencies.iter().map(|dependency| dependency.name.clone()).collect())
}

fn is_declared(function: &Function) -> bool {
    !function.trusted
        && (function.verified
            || !function.requires.is_empty()
            || !function.ensures.is_empty()
            || function.total
            || function.never_panics
            || !function.signals.is_empty()
            || function.no_throw)
}

pub(crate) fn is_recursive(program: &Program, function: &Function) -> bool {
    if !is_declared(function) {
        return false;
    }
    let mut stack: Vec<String> = collect_calls(&function.body).into_iter().collect();
    let mut visited = BTreeSet::new();
    while let Some(name) = stack.pop() {
        if name == function.name {
            return true;
        }
        if !visited.insert(name.clone()) {
            continue;
        }
        let Some(callee) = program.functions.iter().find(|candidate| candidate.name == name) else {
            continue;
        };
        if !is_declared(callee) {
            continue;
        }
        stack.extend(collect_calls(&callee.body));
    }
    false
}

fn is_recursive_call(program: &Program, caller_name: &str, callee_name: &str) -> bool {
    if caller_name == callee_name {
        return true;
    }
    let Some(callee) = function_named(program, callee_name) else {
        return false;
    };
    if !is_declared(callee) {
        return false;
    }
    let mut stack: Vec<String> = collect_calls(&callee.body).into_iter().collect();
    let mut visited = BTreeSet::new();
    while let Some(name) = stack.pop() {
        if name == caller_name {
            return true;
        }
        if !visited.insert(name.clone()) {
            continue;
        }
        let Some(next) = function_named(program, &name) else {
            continue;
        };
        if !is_declared(next) {
            continue;
        }
        stack.extend(collect_calls(&next.body));
    }
    false
}

/// Reject function-level `@decreases` on functions that are not recursive.
pub(crate) fn validate_recursive_decreases(program: &Program) -> Result<(), String> {
    for function in &program.functions {
        if function.is_async && is_recursive(program, function) {
            return Err(format!("async recursive function {} is not supported", function.name));
        }
        if function.decreases.is_some() && !function.trusted && !is_recursive(program, function) {
            return Err(format!(
                "function-level @decreases on {} is not supported unless the function is recursive",
                function.name
            ));
        }
    }
    Ok(())
}

/// Check that contracts only name parameters (or `result`/`old(param)` where
/// allowed) and that postconditions do not use bare reassigned parameters.
pub fn validate_contracts(function: &Function) -> Result<(), String> {
    if let Some(decreases) = &function.decreases {
        let mut vars = Vec::new();
        collect_contract_num_vars(decreases, &mut vars)?;
        for (name, ty) in vars {
            if ty == Type::Boolean {
                return Err(format!(
                    "boolean variable in @decreases of function {}",
                    function.name
                ));
            }
            let Some(param) = function.params.iter().find(|param| param.name == name) else {
                return Err(format!(
                    "unknown variable {name} in @decreases of function {}",
                    function.name
                ));
            };
            if param.ty != Type::Number {
                return Err(format!(
                    "non-numeric variable {name} in @decreases of function {}",
                    function.name
                ));
            }
        }
        decreases.to_lin().map_err(|error| {
            format!("invalid @decreases of function {}: {error}", function.name)
        })?;
    }
    let assigned = assigned_vars(&function.body);
    for (signal, _) in &function.signals {
        let mut variables = Vec::new();
        collect_contract_vars(signal, &mut variables)?;
        if function.params.iter().any(|param| param.name == "exception")
            || variables.iter().any(|(name, ty)| {
                name == "result"
                    || *ty == Type::String
                    || (name == "exception" && *ty != Type::Number)
            })
        {
            return Err(
                "@signals reserves exception for the numeric payload and cannot use result"
                    .to_owned(),
            );
        }
        let checked = signal.subst(
            &BTreeMap::from([("exception".to_owned(), NumExpr::Const(0))]),
            &BTreeMap::new(),
        );
        validate_contract_formula(function, &checked, true, &assigned)?;
    }
    for requires in &function.requires {
        validate_contract_formula(function, requires, false, &assigned)?;
    }
    for ensures in &function.ensures {
        validate_contract_formula(function, ensures, true, &assigned)?;
    }
    Ok(())
}

fn validate_contract_formula(
    function: &Function,
    formula: &BoolExpr,
    is_ensures: bool,
    assigned: &BTreeSet<String>,
) -> Result<(), String> {
    let mut vars = Vec::new();
    collect_contract_vars(formula, &mut vars)?;
    for (name, expected) in vars {
        if name == "result" {
            if !is_ensures {
                return Err(format!("result is only allowed in @ensures of {}", function.name));
            }
            if function.return_type != expected {
                return Err(format!("result in @ensures of {} has the wrong type", function.name));
            }
            continue;
        }
        if let Some(parameter) = name.strip_prefix("old(").and_then(|rest| rest.strip_suffix(')')) {
            if !is_ensures {
                return Err(format!(
                    "old({parameter}) is only allowed in @ensures of {}",
                    function.name
                ));
            }
            let Some(param) = function.params.iter().find(|param| param.name == parameter) else {
                return Err(format!(
                    "old({parameter}) in @ensures of {} refers to an unknown parameter",
                    function.name
                ));
            };
            if param.ty != expected {
                return Err(format!(
                    "old({parameter}) in @ensures of {} has the wrong type",
                    function.name
                ));
            }
            continue;
        }
        let Some(param) = function.params.iter().find(|param| param.name == name) else {
            return Err(format!("unknown contract variable {name} in function {}", function.name));
        };
        if param.ty != expected {
            return Err(format!(
                "contract variable {name} in function {} has the wrong type",
                function.name
            ));
        }
        if is_ensures && assigned.contains(&name) {
            return Err(format!(
                "postcondition of {} refers to reassigned parameter {name}; use old({name})",
                function.name
            ));
        }
    }
    Ok(())
}

fn collect_contract_vars(
    expression: &BoolExpr,
    out: &mut Vec<(String, Type)>,
) -> Result<(), String> {
    match expression {
        BoolExpr::Await(value) | BoolExpr::Not(value) => collect_contract_vars(value, out),
        BoolExpr::True | BoolExpr::False => Ok(()),
        BoolExpr::Var(name) => {
            out.push((name.clone(), Type::Boolean));
            Ok(())
        }
        BoolExpr::And(left, right)
        | BoolExpr::Or(left, right)
        | BoolExpr::Implies(left, right)
        | BoolExpr::Iff(left, right) => {
            collect_contract_vars(left, out)?;
            collect_contract_vars(right, out)
        }
        BoolExpr::Compare(_, left, right) => {
            collect_contract_num_vars(left, out)?;
            collect_contract_num_vars(right, out)
        }
        BoolExpr::StringEq { left, right } => {
            for operand in [left, right] {
                match operand {
                    StringExpr::Const(_) => {}
                    StringExpr::Var(name) => out.push((name.clone(), Type::String)),
                    _ => return Err("unsupported string contract operand".to_owned()),
                }
            }
            Ok(())
        }
        BoolExpr::StringMethod { .. } | BoolExpr::Call { .. } | BoolExpr::DynamicIndex { .. } => {
            Err("unsupported expression in contract".to_owned())
        }
        BoolExpr::Ite { .. } => {
            Err("conditional expressions are not allowed in contracts".to_owned())
        }
        BoolExpr::ArrayIndex { .. } => Err("indexing is not allowed in contracts".to_owned()),
    }
}

fn collect_contract_num_vars(
    expression: &NumExpr,
    out: &mut Vec<(String, Type)>,
) -> Result<(), String> {
    match expression {
        NumExpr::Await(value) | NumExpr::Neg(value) => collect_contract_num_vars(value, out),
        NumExpr::Decimal(_) | NumExpr::Const(_) => Ok(()),
        NumExpr::Var(name) => {
            out.push((name.clone(), Type::Number));
            Ok(())
        }
        NumExpr::Add(left, right)
        | NumExpr::Sub(left, right)
        | NumExpr::Mul(left, right)
        | NumExpr::Div { left, right, .. } => {
            collect_contract_num_vars(left, out)?;
            collect_contract_num_vars(right, out)
        }
        NumExpr::Call { .. }
        | NumExpr::Index { .. }
        | NumExpr::DynamicIndex { .. }
        | NumExpr::Length { .. }
        | NumExpr::StringMethod { .. }
        | NumExpr::Ite { .. } => Err("unsupported expression in contract".to_owned()),
        NumExpr::StringLength(text) => match text.as_ref() {
            StringExpr::Const(_) => Ok(()),
            StringExpr::Var(name) => {
                out.push((name.clone(), Type::String));
                Ok(())
            }
            _ => Err("unsupported string length in contract".to_owned()),
        },
    }
}

#[expect(dead_code, reason = "retained for structural call-dependency validation")]
fn program_has_function(program: &Program, name: &str) -> bool {
    program.functions.iter().any(|function| function.name == name)
}

#[expect(dead_code, reason = "retained for structural call-dependency validation")]
fn bool_expr_has_user_call(expression: &BoolExpr, program: &Program) -> bool {
    match expression {
        BoolExpr::Await(value) | BoolExpr::Not(value) => bool_expr_has_user_call(value, program),
        BoolExpr::DynamicIndex { index, .. } => num_expr_has_user_call(index, program),
        BoolExpr::True | BoolExpr::False | BoolExpr::Var(_) | BoolExpr::ArrayIndex { .. } => false,
        BoolExpr::And(left, right)
        | BoolExpr::Or(left, right)
        | BoolExpr::Implies(left, right)
        | BoolExpr::Iff(left, right) => {
            bool_expr_has_user_call(left, program) || bool_expr_has_user_call(right, program)
        }
        BoolExpr::Compare(_, left, right) => {
            num_expr_has_user_call(left, program) || num_expr_has_user_call(right, program)
        }
        BoolExpr::StringEq { left, right } => {
            string_expr_has_user_call(left, program) || string_expr_has_user_call(right, program)
        }
        BoolExpr::StringMethod { object, args, .. } => {
            string_expr_has_user_call(object, program)
                || args.iter().any(|argument| expr_has_user_call(argument, program))
        }
        BoolExpr::Call { name, args, .. } => {
            program_has_function(program, name)
                || args.iter().any(|argument| expr_has_user_call(argument, program))
        }
        BoolExpr::Ite { cond, then_value, else_value } => {
            bool_expr_has_user_call(cond, program)
                || bool_expr_has_user_call(then_value, program)
                || bool_expr_has_user_call(else_value, program)
        }
    }
}

#[expect(dead_code, reason = "retained for structural call-dependency validation")]
fn num_expr_has_user_call(expression: &NumExpr, program: &Program) -> bool {
    match expression {
        NumExpr::Await(value) | NumExpr::Neg(value) => num_expr_has_user_call(value, program),
        NumExpr::DynamicIndex { index, .. } => num_expr_has_user_call(index, program),
        NumExpr::Decimal(_)
        | NumExpr::Const(_)
        | NumExpr::Var(_)
        | NumExpr::Index { .. }
        | NumExpr::Length { .. } => false,
        NumExpr::Add(left, right)
        | NumExpr::Sub(left, right)
        | NumExpr::Mul(left, right)
        | NumExpr::Div { left, right, .. } => {
            num_expr_has_user_call(left, program) || num_expr_has_user_call(right, program)
        }
        NumExpr::Call { name, args, .. } => {
            program_has_function(program, name)
                || args.iter().any(|argument| expr_has_user_call(argument, program))
        }
        NumExpr::StringLength(value) => string_expr_has_user_call(value, program),
        NumExpr::StringMethod { object, args, .. } => {
            string_expr_has_user_call(object, program)
                || args.iter().any(|argument| expr_has_user_call(argument, program))
        }
        NumExpr::Ite { cond, then_value, else_value } => {
            bool_expr_has_user_call(cond, program)
                || num_expr_has_user_call(then_value, program)
                || num_expr_has_user_call(else_value, program)
        }
    }
}

#[expect(dead_code, reason = "retained for structural call-dependency validation")]
fn string_expr_has_user_call(expression: &StringExpr, program: &Program) -> bool {
    match expression {
        StringExpr::Await(value) => string_expr_has_user_call(value, program),
        StringExpr::Const(_) | StringExpr::Var(_) | StringExpr::Index { .. } => false,
        StringExpr::Concat(left, right) => {
            string_expr_has_user_call(left, program) || string_expr_has_user_call(right, program)
        }
        StringExpr::ArrayIndex { array, .. } => string_expr_has_user_call(array, program),
        StringExpr::Method { object, args, .. } => {
            string_expr_has_user_call(object, program)
                || args.iter().any(|argument| expr_has_user_call(argument, program))
        }
    }
}

#[expect(dead_code, reason = "retained for structural call-dependency validation")]
fn expr_has_user_call(expression: &Expr, program: &Program) -> bool {
    match expression {
        Expr::Await(value) => expr_has_user_call(value, program),
        Expr::Var(_)
        | Expr::String(_)
        | Expr::Index { .. }
        | Expr::Error(_)
        | Expr::Field { .. } => false,
        Expr::Num(value) => num_expr_has_user_call(value, program),
        Expr::Bool(value) => bool_expr_has_user_call(value, program),
        Expr::Call { name, args, .. } => {
            program_has_function(program, name)
                || args.iter().any(|argument| expr_has_user_call(argument, program))
        }
        Expr::Array(elements) => {
            elements.iter().any(|element| expr_has_user_call(element, program))
        }
        Expr::BoolArray(elements) => {
            elements.iter().any(|element| expr_has_user_call(element, program))
        }
        Expr::Record(fields) => fields.iter().any(|(_, value)| expr_has_user_call(value, program)),
        Expr::StringArray(elements) => {
            elements.iter().any(|element| string_expr_has_user_call(element, program))
        }
        Expr::StringConcat { left, right } => {
            string_expr_has_user_call(left, program) || string_expr_has_user_call(right, program)
        }
        Expr::StringSplit { object, separator, limit } => {
            string_expr_has_user_call(object, program)
                || string_expr_has_user_call(separator, program)
                || limit.as_ref().is_some_and(|limit| num_expr_has_user_call(limit, program))
        }
        Expr::StringArrayIndex { array, .. } => expr_has_user_call(array, program),
        Expr::StringValue(value) | Expr::DynamicError(value) => {
            string_expr_has_user_call(value, program)
        }
    }
}

fn havoc_loop_state(
    state: &State,
    body: &[Stmt],
    ctx: &mut VcContext<'_>,
) -> Result<State, String> {
    let mut havoc = state.clone();
    for name in assigned_vars(body) {
        let Some(ty) = state.type_of(&name) else {
            continue;
        };
        let fresh = ctx.fresh("loop");
        match ty {
            Type::Number => havoc.insert_num(name, NumExpr::Var(fresh)),
            Type::Boolean => havoc.insert_bool(name, BoolExpr::Var(fresh)),
            Type::Void => return Err(format!("void variable {name} in loop")),
            Type::NumberArray => {
                return Err(format!("array variable {name} assigned in loop is not supported"));
            }
            Type::StringArray => {
                return Err(format!(
                    "string array variable {name} assigned in loop is not supported"
                ));
            }
            Type::BooleanArray => {
                return Err(format!(
                    "boolean array variable {name} assigned in loop is not supported"
                ));
            }
            Type::Record => {
                return Err(format!("record variable {name} assigned in loop is not supported"));
            }
            Type::String => {
                return Err(format!("string variable {name} assigned in loop is not supported"));
            }
        }
    }
    Ok(havoc)
}

fn process_loop_body_paths(
    body_paths: Vec<Path>,
    invariant_expr: &BoolExpr,
    invariant_clauses: &[(BoolExpr, SourceSpan)],
    measure_before: Option<&NumExpr>,
    decreases: Option<&NumExpr>,
    invariant_spans: &[SourceSpan],
    loop_span: SourceSpan,
    decreases_span: SourceSpan,
    ctx: &mut VcContext<'_>,
) -> Result<(Vec<Path>, Vec<Path>, Vec<Path>, bool), String> {
    let mut break_paths = Vec::new();
    let mut throw_paths = Vec::new();
    let mut return_paths = Vec::new();
    let mut can_continue = false;
    for mut body_path in body_paths {
        if let Flow::Throw(_) = body_path.flow {
            throw_paths.push(body_path);
            continue;
        }
        if let Flow::Jump { depth, breaking } = body_path.flow {
            body_path.flow = match depth {
                0 => return Err("invalid jump depth".to_owned()),
                1 if breaking => Flow::Break,
                1 => Flow::Continue,
                _ => Flow::Jump { depth: depth - 1, breaking },
            };
            return_paths.push(body_path);
            continue;
        }
        if body_path.flow == Flow::Return {
            return_paths.push(body_path);
            continue;
        }
        let body_state = body_path.state.clone();
        let mut invariant_after = Formula::True;
        if invariant_clauses.is_empty() {
            invariant_after =
                eval_bool(invariant_expr, &body_state, &mut body_path.cond, ctx)?.to_formula()?;
            let fallback = invariant_spans.first().copied().unwrap_or(loop_span);
            ctx.add_obligation(
                "loop-invariant",
                &body_path.cond,
                invariant_after.clone(),
                fallback,
            );
        } else {
            for (clause, span) in invariant_clauses {
                let mut clause_cond = body_path.cond.clone();
                let formula =
                    eval_bool(clause, &body_state, &mut clause_cond, ctx)?.to_formula()?;
                ctx.add_obligation("loop-invariant", &clause_cond, formula.clone(), *span);
                invariant_after = Formula::and(invariant_after, formula);
            }
        }
        if body_path.flow == Flow::Break {
            body_path.cond.push(invariant_after);
            break_paths.push(body_path);
            continue;
        }
        can_continue = true;
        if let Some(measure_before) = measure_before {
            let Some(measure) = decreases else {
                return Err("total loop needs @decreases".to_owned());
            };
            let measure_after = eval_num(measure, &body_state, &mut body_path.cond, ctx)?;
            let before_lin = measure_before.to_lin()?;
            let after_lin = measure_after.to_lin()?;
            let after_plus_one = after_lin
                .add(&Lin::constant(Rat::from_i128(1)))
                .ok_or_else(|| "cannot add to loop measure".to_owned())?;
            ctx.add_obligation(
                "loop-measure-nonnegative-after",
                &body_path.cond,
                Formula::le(Lin::zero(), after_lin),
                decreases_span,
            );
            ctx.add_obligation(
                "loop-decreases",
                &body_path.cond,
                Formula::le(after_plus_one, before_lin),
                decreases_span,
            );
        }
    }
    Ok((break_paths, throw_paths, return_paths, can_continue))
}

fn run_loop_iteration(
    body: &[Stmt],
    start_path: Path,
    invariant_expr: &BoolExpr,
    invariant_clauses: &[(BoolExpr, SourceSpan)],
    measure_before: Option<&NumExpr>,
    decreases: Option<&NumExpr>,
    invariant_spans: &[SourceSpan],
    loop_span: SourceSpan,
    decreases_span: SourceSpan,
    ctx: &mut VcContext<'_>,
) -> Result<(Vec<Path>, Vec<Path>, Vec<Path>, bool), String> {
    let body_paths = process_stmts(body, vec![start_path], ctx)?;
    process_loop_body_paths(
        body_paths,
        invariant_expr,
        invariant_clauses,
        measure_before,
        decreases,
        invariant_spans,
        loop_span,
        decreases_span,
        ctx,
    )
}

fn check_signals(
    ctx: &mut VcContext<'_>,
    payload: &NumExpr,
    cond: &[Formula],
    span: SourceSpan,
) -> Result<(), String> {
    let mut nums = ctx.old_nums.clone();
    let mut bools = ctx.old_bools.clone();
    for (name, value) in &ctx.old_nums {
        nums.insert(format!("old({name})"), value.clone());
    }
    for (name, value) in &ctx.old_bools {
        bools.insert(format!("old({name})"), value.clone());
    }
    nums.insert("exception".to_owned(), payload.clone());
    for (signal, clause) in &ctx.function.signals {
        let goal = signal.subst(&nums, &bools).to_formula()?;
        ctx.add_obligation_with_clause(
            "signals",
            cond,
            goal,
            span,
            Some(*clause),
            ctx.function.module_path.clone(),
        );
    }
    Ok(())
}

fn add_ensures_obligations(path: &Path, ctx: &mut VcContext<'_>) -> Result<(), String> {
    for (index, ensures) in ctx.function.ensures.iter().enumerate() {
        let mut nums = path.state.nums.clone();
        let mut bools = path.state.bools.clone();
        for (name, value) in &ctx.old_nums {
            nums.insert(format!("old({name})"), value.clone());
        }
        for (name, value) in &ctx.old_bools {
            bools.insert(format!("old({name})"), value.clone());
        }
        if let Some(result) = &path.return_value {
            match result {
                Expr::Num(number) => {
                    nums.insert("result".to_owned(), number.clone());
                }
                Expr::Bool(boolean) => {
                    bools.insert("result".to_owned(), boolean.clone());
                }
                Expr::Await(_) => {
                    return Err("unresolved await in return value".to_owned());
                }
                Expr::Call { .. } => {
                    return Err("unresolved call in return value".to_owned());
                }
                Expr::Var(_) => {
                    if ctx.function.return_type != Type::String {
                        return Err("unresolved variable in return value".to_owned());
                    }
                }
                Expr::Array(_) | Expr::BoolArray(_) => {
                    return Err("array return values are not supported".to_owned());
                }
                Expr::Record(_) | Expr::Field { .. } => {
                    return Err("object return values are not supported".to_owned());
                }
                Expr::StringArray(_) | Expr::StringSplit { .. } => {
                    return Err("string array return values are not supported".to_owned());
                }
                Expr::StringArrayIndex { .. } => {
                    return Err("unresolved string array index in return value".to_owned());
                }
                Expr::String(_) => {
                    if ctx.function.return_type != Type::String {
                        return Err("string return values are not supported".to_owned());
                    }
                }
                Expr::StringConcat { .. } => {
                    return Err("unresolved string concatenation in return value".to_owned());
                }
                Expr::StringValue(_) => {
                    return Err("unresolved string expression in return value".to_owned());
                }
                Expr::Index { .. } => {
                    return Err("unresolved index expression in return value".to_owned());
                }
                Expr::Error(_) | Expr::DynamicError(_) => {
                    return Err("new Error cannot be returned".to_owned());
                }
            }
        }
        let mut strings = BTreeMap::new();
        for param in &ctx.function.params {
            if param.ty == Type::String {
                strings.insert(format!("old({})", param.name), StringExpr::Var(param.name.clone()));
            }
        }
        match &path.return_value {
            Some(Expr::String(value)) => {
                strings.insert("result".to_owned(), StringExpr::Const(value.clone()));
            }
            Some(Expr::Var(name)) => {
                strings.insert("result".to_owned(), StringExpr::Var(name.clone()));
            }
            _ => {}
        }
        let formula = ensures.bind_strings(&strings).subst(&nums, &bools).to_formula()?;
        let clause_span = ctx.function.ensures_spans.get(index).copied();
        let clause_module_path = clause_span.and_then(|_| ctx.function.module_path.clone());
        ctx.add_obligation_with_clause(
            "ensures",
            &path.cond,
            formula,
            path.return_span.unwrap_or(ctx.function.span),
            clause_span,
            clause_module_path,
        );
    }
    Ok(())
}

fn process_stmts(
    stmts: &[Stmt],
    paths: Vec<Path>,
    ctx: &mut VcContext<'_>,
) -> Result<Vec<Path>, String> {
    let mut current = paths;
    let mut finished = Vec::new();
    for stmt in stmts {
        if current.is_empty() {
            break;
        }
        let mut next = Vec::new();
        for path in current {
            if path.flow != Flow::Normal {
                finished.push(path);
                continue;
            }
            // Nested statements drain only their own exceptional continuations.
            let mark = ctx.exceptional_exits.len();
            process_stmt(stmt, path, ctx, &mut next)?;
            next.extend(ctx.exceptional_exits.drain(mark..));
        }
        if next.len() > 256 {
            return Err("too many symbolic paths".to_owned());
        }
        current = next;
    }
    finished.extend(current);
    Ok(finished)
}

fn process_stmt(
    stmt: &Stmt,
    mut path: Path,
    ctx: &mut VcContext<'_>,
    out: &mut Vec<Path>,
) -> Result<(), String> {
    match stmt {
        Stmt::Let { name, ty, value } => {
            let state = path.state.clone();
            let (value, actual) = eval_expr(value, &state, &mut path.cond, ctx)?;
            if actual == Type::Void {
                return Err(format!("cannot bind a void value to {name}"));
            }
            if let Some(expected) = ty
                && *expected != actual
            {
                return Err(format!(
                    "type mismatch for {name}: expected {expected:?}, got {actual:?}"
                ));
            }
            if path.state.type_of(name).is_some() {
                return Err(format!("shadowing variable {name} is not supported"));
            }
            let mut next_state = path.state.clone();
            match value {
                Expr::Num(number) => next_state.insert_num(name.clone(), number),
                Expr::Bool(boolean) => next_state.insert_bool(name.clone(), boolean),
                Expr::Array(elements) => {
                    let mut numbers = Vec::with_capacity(elements.len());
                    for element in elements {
                        let Expr::Num(number) = element else {
                            return Err(format!("array elements for {name} must be numbers"));
                        };
                        numbers.push(number);
                    }
                    next_state.insert_array(name.clone(), numbers);
                }
                Expr::BoolArray(elements) => {
                    let mut booleans = Vec::with_capacity(elements.len());
                    for element in elements {
                        let Expr::Bool(boolean) = element else {
                            return Err(format!(
                                "boolean array elements for {name} must be booleans"
                            ));
                        };
                        booleans.push(boolean);
                    }
                    next_state.insert_bool_array(name.clone(), booleans);
                }
                Expr::Record(fields) => {
                    let mut record = BTreeMap::new();
                    for (field, value) in fields {
                        let ty = match &value {
                            Expr::Num(_) => Type::Number,
                            Expr::Bool(_) => Type::Boolean,
                            Expr::String(_) | Expr::Var(_) => Type::String,
                            _ => {
                                return Err(format!(
                                    "record field {field} for {name} must be a scalar value"
                                ));
                            }
                        };
                        record.insert(field, (value, ty));
                    }
                    next_state.insert_record(name.clone(), record);
                }
                Expr::Field { .. } => {
                    return Err(format!("unresolved field access in let binding {name}"));
                }
                Expr::StringArray(elements) => {
                    next_state.insert_string_array(name.clone(), elements);
                }
                Expr::StringSplit { .. } => {
                    return Err("unresolved string split in let binding".to_owned());
                }
                Expr::StringArrayIndex { .. } => {
                    return Err("unresolved string array index in let binding".to_owned());
                }
                Expr::String(value) => next_state.insert_string(name.clone(), value),
                Expr::StringConcat { .. } => {
                    return Err("unresolved string concatenation in let binding".to_owned());
                }
                Expr::StringValue(_) => {
                    return Err("unresolved string expression in let binding".to_owned());
                }
                Expr::Index { .. } => {
                    return Err("unresolved index expression in let binding".to_owned());
                }
                Expr::Await(_) => return Err("unresolved await in let binding".to_owned()),
                Expr::Call { .. } => return Err("unresolved call in let binding".to_owned()),
                Expr::Var(origin) if actual == Type::String => {
                    next_state.insert_symbolic_string(name.clone(), origin);
                }
                Expr::Var(_) => return Err("unresolved variable in let binding".to_owned()),
                Expr::Error(_) | Expr::DynamicError(_) => {
                    return Err("new Error cannot be bound to a variable".to_owned());
                }
            }
            out.push(Path {
                state: next_state,
                cond: path.cond,
                flow: Flow::Normal,
                return_value: None,
                return_span: None,
                thrown_value: None,
            });
        }
        Stmt::Assign { name, value } => {
            let state = path.state.clone();
            let (value, ty) = eval_expr(value, &state, &mut path.cond, ctx)?;
            let Some(existing) = path.state.type_of(name) else {
                return Err(format!("assignment to unbound variable {name}"));
            };
            if existing != ty {
                return Err(format!("assignment to {name} changes its type"));
            }
            let mut next_state = path.state.clone();
            match value {
                Expr::Num(number) => {
                    next_state.nums.insert(name.clone(), number);
                }
                Expr::Bool(boolean) => {
                    next_state.bools.insert(name.clone(), boolean);
                }
                Expr::Array(elements) => {
                    let mut numbers = Vec::with_capacity(elements.len());
                    for element in elements {
                        let Expr::Num(number) = element else {
                            return Err(format!(
                                "array elements assigned to {name} must be numbers"
                            ));
                        };
                        numbers.push(number);
                    }
                    next_state.insert_array(name.clone(), numbers);
                }
                Expr::BoolArray(elements) => {
                    let mut booleans = Vec::with_capacity(elements.len());
                    for element in elements {
                        let Expr::Bool(boolean) = element else {
                            return Err(format!(
                                "boolean array elements assigned to {name} must be booleans"
                            ));
                        };
                        booleans.push(boolean);
                    }
                    next_state.insert_bool_array(name.clone(), booleans);
                }
                Expr::Record(fields) => {
                    let mut record = BTreeMap::new();
                    for (field, value) in fields {
                        let ty = match &value {
                            Expr::Num(_) => Type::Number,
                            Expr::Bool(_) => Type::Boolean,
                            Expr::String(_) | Expr::Var(_) => Type::String,
                            _ => {
                                return Err(format!(
                                    "record field {field} for {name} must be a scalar value"
                                ));
                            }
                        };
                        record.insert(field, (value, ty));
                    }
                    next_state.insert_record(name.clone(), record);
                }
                Expr::Field { .. } => {
                    return Err(format!("unresolved field access in assignment to {name}"));
                }
                Expr::StringArray(elements) => {
                    next_state.insert_string_array(name.clone(), elements);
                }
                Expr::StringSplit { .. } => {
                    return Err("unresolved string split in assignment".to_owned());
                }
                Expr::StringArrayIndex { .. } => {
                    return Err("unresolved string array index in assignment".to_owned());
                }
                Expr::String(value) => {
                    next_state.insert_string(name.clone(), value);
                }
                Expr::StringConcat { .. } => {
                    return Err("unresolved string concatenation in assignment".to_owned());
                }
                Expr::StringValue(_) => {
                    return Err("unresolved string expression in assignment".to_owned());
                }
                Expr::Index { .. } => {
                    return Err("unresolved index expression in assignment".to_owned());
                }
                Expr::Await(_) => return Err("unresolved await in assignment".to_owned()),
                Expr::Call { .. } => return Err("unresolved call in assignment".to_owned()),
                Expr::Var(origin) if existing == Type::String => {
                    next_state.insert_symbolic_string(name.clone(), origin);
                }
                Expr::Var(_) => return Err("unresolved variable in assignment".to_owned()),
                Expr::Error(_) | Expr::DynamicError(_) => {
                    return Err("new Error cannot be assigned".to_owned());
                }
            }
            out.push(Path {
                state: next_state,
                cond: path.cond,
                flow: Flow::Normal,
                return_value: None,
                return_span: None,
                thrown_value: None,
            });
        }
        Stmt::AssignIndex { name, index, value } => {
            let (name, index) = (&name.value, &index.value);
            let state = path.state.clone();
            let (value, ty) = eval_expr(value, &state, &mut path.cond, ctx)?;
            let Some(existing) = path.state.type_of(name) else {
                return Err(format!("assignment to unbound array {name}"));
            };
            let mut next_state = path.state.clone();
            match existing {
                Type::NumberArray => {
                    if ty != Type::Number {
                        return Err(format!(
                            "array element assignment to {name} requires a number"
                        ));
                    }
                    let Expr::Num(number) = value else {
                        return Err(format!(
                            "array element assignment to {name} requires a number"
                        ));
                    };
                    let Some(array) = path.state.array_of(name) else {
                        return Err(format!("unbound array variable {name}"));
                    };
                    if *index >= array.len() {
                        return Err(format!(
                            "array index {index} out of bounds for {name} (length {})",
                            array.len()
                        ));
                    }
                    if let Some(array) = next_state.arrays.get_mut(name) {
                        array[*index] = number;
                    }
                }
                Type::StringArray => {
                    if ty != Type::String {
                        return Err(format!(
                            "string array element assignment to {name} requires a string"
                        ));
                    }
                    let Expr::String(string) = value else {
                        return Err(format!(
                            "string array element assignment to {name} requires a string"
                        ));
                    };
                    let Some(array) = path.state.string_array_of(name) else {
                        return Err(format!("unbound string array variable {name}"));
                    };
                    if *index >= array.len() {
                        return Err(format!(
                            "string array index {index} out of bounds for {name} (length {})",
                            array.len()
                        ));
                    }
                    if let Some(array) = next_state.string_arrays.get_mut(name) {
                        array[*index] = StringExpr::Const(string);
                    }
                }
                Type::BooleanArray => {
                    if ty != Type::Boolean {
                        return Err(format!(
                            "boolean array element assignment to {name} requires a boolean"
                        ));
                    }
                    let Expr::Bool(boolean) = value else {
                        return Err(format!(
                            "boolean array element assignment to {name} requires a boolean"
                        ));
                    };
                    let Some(array) = path.state.bool_array_of(name) else {
                        return Err(format!("unbound boolean array variable {name}"));
                    };
                    if *index >= array.len() {
                        return Err(format!(
                            "boolean array index {index} out of bounds for {name} (length {})",
                            array.len()
                        ));
                    }
                    if let Some(array) = next_state.bool_arrays.get_mut(name) {
                        array[*index] = boolean;
                    }
                }
                _ => return Err(format!("assignment target {name} is not an array")),
            }
            out.push(Path {
                state: next_state,
                cond: path.cond,
                flow: Flow::Normal,
                return_value: None,
                return_span: None,
                thrown_value: None,
            });
        }
        Stmt::AssignDynamicIndex { name, index, value, span } => {
            let name = &name.value;
            let state = path.state.clone();
            let index_value = eval_num(index, &state, &mut path.cond, ctx)?;
            let (value, ty) = eval_expr(value, &state, &mut path.cond, ctx)?;
            let Some(existing) = path.state.type_of(name) else {
                return Err(format!("assignment to unbound array {name}"));
            };
            let mut next_state = path.state.clone();
            match existing {
                Type::NumberArray => {
                    if ty != Type::Number {
                        return Err(format!(
                            "array element assignment to {name} requires a number"
                        ));
                    }
                    let Expr::Num(number) = value else {
                        return Err(format!(
                            "array element assignment to {name} requires a number"
                        ));
                    };
                    let Some(array) = path.state.array_of(name) else {
                        return Err(format!("unbound array variable {name}"));
                    };
                    if let NumExpr::Const(index) = &index_value {
                        if *index < 0 || *index >= i128::try_from(array.len()).unwrap_or(i128::MAX)
                        {
                            return Err(format!(
                                "array index {index} out of bounds for {name} (length {})",
                                array.len()
                            ));
                        }
                        if let Some(array) = next_state.arrays.get_mut(name) {
                            array[*index as usize] = number;
                        }
                    } else {
                        let index_lin = index_value.to_lin()?;
                        ctx.add_obligation(
                            "array-index-bounds",
                            path.cond.as_slice(),
                            dynamic_index_membership(&index_lin, array.len()),
                            *span,
                        );
                        let mut updated = Vec::with_capacity(array.len());
                        for (slot, old) in array.iter().enumerate() {
                            updated.push(NumExpr::Ite {
                                cond: Box::new(BoolExpr::compare(
                                    CmpOp::Eq,
                                    index_value.clone(),
                                    NumExpr::Const(slot as i128),
                                )),
                                then_value: Box::new(number.clone()),
                                else_value: Box::new(old.clone()),
                            });
                        }
                        next_state.insert_array(name.clone(), updated);
                    }
                }
                Type::BooleanArray => {
                    if ty != Type::Boolean {
                        return Err(format!(
                            "boolean array element assignment to {name} requires a boolean"
                        ));
                    }
                    let Expr::Bool(boolean) = value else {
                        return Err(format!(
                            "boolean array element assignment to {name} requires a boolean"
                        ));
                    };
                    let Some(array) = path.state.bool_array_of(name) else {
                        return Err(format!("unbound boolean array variable {name}"));
                    };
                    if let NumExpr::Const(index) = &index_value {
                        if *index < 0 || *index >= i128::try_from(array.len()).unwrap_or(i128::MAX)
                        {
                            return Err(format!(
                                "boolean array index {index} out of bounds for {name} (length {})",
                                array.len()
                            ));
                        }
                        if let Some(array) = next_state.bool_arrays.get_mut(name) {
                            array[*index as usize] = boolean;
                        }
                    } else {
                        let index_lin = index_value.to_lin()?;
                        ctx.add_obligation(
                            "array-index-bounds",
                            path.cond.as_slice(),
                            dynamic_index_membership(&index_lin, array.len()),
                            *span,
                        );
                        let mut updated = Vec::with_capacity(array.len());
                        for (slot, old) in array.iter().enumerate() {
                            updated.push(BoolExpr::Ite {
                                cond: Box::new(BoolExpr::compare(
                                    CmpOp::Eq,
                                    index_value.clone(),
                                    NumExpr::Const(slot as i128),
                                )),
                                then_value: Box::new(boolean.clone()),
                                else_value: Box::new(old.clone()),
                            });
                        }
                        next_state.insert_bool_array(name.clone(), updated);
                    }
                }
                _ => {
                    return Err(format!(
                        "dynamic assignment to {name} is only supported for number[] and boolean[]"
                    ));
                }
            }
            out.push(Path {
                state: next_state,
                cond: path.cond,
                flow: Flow::Normal,
                return_value: None,
                return_span: None,
                thrown_value: None,
            });
        }
        Stmt::ArrayCopy { source, destination, ty } => {
            let source_name = &source.value;
            if path.state.type_of(destination).is_some() {
                return Err(format!("shadowing variable {destination} is not supported"));
            }
            if path.state.type_of(source_name) != Some(*ty) {
                return Err(format!(
                    "array copy source {source_name} does not match copy type {ty:?}"
                ));
            }
            let mut next_state = path.state.clone();
            match ty {
                Type::NumberArray => {
                    let values = path
                        .state
                        .array_of(source_name)
                        .ok_or_else(|| format!("unbound array variable {source_name}"))?
                        .clone();
                    next_state.insert_array(destination.clone(), values);
                }
                Type::StringArray => {
                    let values = path
                        .state
                        .string_array_of(source_name)
                        .ok_or_else(|| format!("unbound string array variable {source_name}"))?
                        .clone();
                    next_state.insert_string_array(destination.clone(), values);
                }
                Type::BooleanArray => {
                    let values = path
                        .state
                        .bool_array_of(source_name)
                        .ok_or_else(|| format!("unbound boolean array variable {source_name}"))?
                        .clone();
                    next_state.insert_bool_array(destination.clone(), values);
                }
                _ => return Err("array copies are only supported for scalar arrays".to_owned()),
            }
            out.push(Path {
                state: next_state,
                cond: path.cond,
                flow: Flow::Normal,
                return_value: None,
                return_span: None,
                thrown_value: None,
            });
        }
        Stmt::ArrayPush { name, value, destination } => {
            let source = &name.value;
            let state = path.state.clone();
            let (value, ty) = eval_expr(value, &state, &mut path.cond, ctx)?;
            let Some(existing) = path.state.type_of(source) else {
                return Err(format!("array push target {source} is not an array"));
            };
            if let Some(destination) = destination
                && path.state.type_of(destination).is_some()
            {
                return Err(format!("shadowing variable {destination} is not supported"));
            }
            let mut next_state = path.state.clone();
            let new_length = match existing {
                Type::NumberArray => {
                    if ty != Type::Number {
                        return Err(format!("array push to {source} requires a number"));
                    }
                    let Expr::Num(number) = value else {
                        return Err(format!("array push to {source} requires a number"));
                    };
                    let mut array = path
                        .state
                        .array_of(source)
                        .ok_or_else(|| format!("unbound array variable {source}"))?
                        .clone();
                    array.push(number);
                    let length = array.len();
                    next_state.insert_array(source.clone(), array);
                    length
                }
                Type::BooleanArray => {
                    if ty != Type::Boolean {
                        return Err(format!("boolean array push to {source} requires a boolean"));
                    }
                    let Expr::Bool(boolean) = value else {
                        return Err(format!("boolean array push to {source} requires a boolean"));
                    };
                    let mut array = path
                        .state
                        .bool_array_of(source)
                        .ok_or_else(|| format!("unbound boolean array variable {source}"))?
                        .clone();
                    array.push(boolean);
                    let length = array.len();
                    next_state.insert_bool_array(source.clone(), array);
                    length
                }
                Type::StringArray => {
                    if ty != Type::String {
                        return Err(format!("string array push to {source} requires a string"));
                    }
                    let Expr::String(string) = value else {
                        return Err(format!(
                            "string array push to {source} requires a concrete string"
                        ));
                    };
                    let mut array = path
                        .state
                        .string_array_of(source)
                        .ok_or_else(|| format!("unbound string array variable {source}"))?
                        .clone();
                    array.push(StringExpr::Const(string));
                    let length = array.len();
                    next_state.insert_string_array(source.clone(), array);
                    length
                }
                _ => return Err(format!("array push target {source} is not an array")),
            };
            if let Some(destination) = destination {
                next_state.insert_num(
                    destination.clone(),
                    NumExpr::Const(i128::try_from(new_length).unwrap_or(i128::MAX)),
                );
            }
            out.push(Path {
                state: next_state,
                cond: path.cond,
                flow: Flow::Normal,
                return_value: None,
                return_span: None,
                thrown_value: None,
            });
        }
        Stmt::ArrayPop { name, destination, ty } => {
            let source = &name.value;
            if let Some(destination) = destination
                && path.state.type_of(destination).is_some()
            {
                return Err(format!("shadowing variable {destination} is not supported"));
            }
            if path.state.type_of(source) != Some(*ty) {
                return Err(format!("array pop target {source} does not match its array type"));
            }
            let mut next_state = path.state.clone();
            match ty {
                Type::NumberArray => {
                    let mut array = path
                        .state
                        .array_of(source)
                        .ok_or_else(|| format!("unbound array variable {source}"))?
                        .clone();
                    let Some(popped) = array.pop() else {
                        return Err(format!("array pop on empty array {source}"));
                    };
                    let popped = resolve_stored_num(&popped, &path.state, &mut path.cond, ctx)?;
                    next_state.insert_array(source.clone(), array);
                    if let Some(destination) = destination {
                        next_state.insert_num(destination.clone(), popped);
                    }
                }
                Type::BooleanArray => {
                    let mut array = path
                        .state
                        .bool_array_of(source)
                        .ok_or_else(|| format!("unbound boolean array variable {source}"))?
                        .clone();
                    let Some(popped) = array.pop() else {
                        return Err(format!("boolean array pop on empty array {source}"));
                    };
                    let popped = resolve_stored_bool(&popped, &path.state, &mut path.cond, ctx)?;
                    next_state.insert_bool_array(source.clone(), array);
                    if let Some(destination) = destination {
                        next_state.insert_bool(destination.clone(), popped);
                    }
                }
                Type::StringArray => {
                    let mut array = path
                        .state
                        .string_array_of(source)
                        .ok_or_else(|| format!("unbound string array variable {source}"))?
                        .clone();
                    let Some(popped) = array.pop() else {
                        return Err(format!("string array pop on empty array {source}"));
                    };
                    next_state.insert_string_array(source.clone(), array);
                    if let Some(destination) = destination {
                        match popped {
                            StringExpr::Const(string) => {
                                next_state.insert_string(destination.clone(), string);
                            }
                            StringExpr::Var(origin) => {
                                next_state.insert_symbolic_string(destination.clone(), origin);
                            }
                            _ => {
                                return Err(
                                    "string array pop returned an unresolved string".to_owned()
                                );
                            }
                        }
                    }
                }
                _ => return Err(format!("array pop target {source} is not an array")),
            }
            out.push(Path {
                state: next_state,
                cond: path.cond,
                flow: Flow::Normal,
                return_value: None,
                return_span: None,
                thrown_value: None,
            });
        }
        Stmt::If { cond, then_branch, else_branch } => {
            let state = path.state.clone();
            let condition = eval_bool(cond, &state, &mut path.cond, ctx)?;
            let condition = condition.to_formula()?;
            let outer_names: BTreeSet<String> = path.state.types.keys().cloned().collect();
            // Concrete loop elements and generated break/continue flags can
            // decide the branch outright. Avoid multiplying impossible paths.
            if matches!(condition, Formula::True | Formula::False) {
                let branch = if condition == Formula::True { then_branch } else { else_branch };
                out.extend(restore_scope(process_stmts(branch, vec![path], ctx)?, &outer_names));
                return Ok(());
            }
            let mut then_path = path.clone();
            then_path.cond.push(condition.clone());
            let mut else_path = path;
            else_path.cond.push(Formula::not(condition));
            let then_paths = process_stmts(then_branch, vec![then_path], ctx)?;
            let else_paths = process_stmts(else_branch, vec![else_path], ctx)?;
            out.extend(restore_scope(then_paths, &outer_names));
            out.extend(restore_scope(else_paths, &outer_names));
        }
        Stmt::While {
            cond,
            decreases,
            span,
            invariant_spans,
            invariant_clauses,
            decreases_span,
            first_var,
            body,
        } => {
            let loop_span = *span;
            let decreases_span = decreases_span.unwrap_or(loop_span);
            let state = path.state.clone();
            let invariant_expr = invariant_clauses
                .iter()
                .map(|(clause, _)| clause.clone())
                .reduce(BoolExpr::and)
                .unwrap_or(BoolExpr::True);
            let mut entry_invariant = Formula::True;
            if invariant_clauses.is_empty() {
                let formula =
                    eval_bool(&invariant_expr, &state, &mut path.cond, ctx)?.to_formula()?;
                let fallback = invariant_spans.first().copied().unwrap_or(loop_span);
                ctx.add_obligation("loop-entry", &path.cond, formula.clone(), fallback);
                entry_invariant = formula;
            } else {
                for (clause, clause_span) in invariant_clauses {
                    let mut clause_cond = path.cond.clone();
                    let formula = eval_bool(clause, &state, &mut clause_cond, ctx)?.to_formula()?;
                    ctx.add_obligation("loop-entry", &clause_cond, formula.clone(), *clause_span);
                    entry_invariant = Formula::and(entry_invariant, formula);
                }
            }
            let mut entry_cond = path.cond.clone();
            entry_cond.push(entry_invariant.clone());
            let entry_measure = if let Some(measure) = decreases {
                Some(eval_num(measure, &state, &mut entry_cond, ctx)?)
            } else if ctx.total {
                return Err("total loop needs @decreases".to_owned());
            } else {
                None
            };
            if first_var.is_none()
                && let Some(measure) = &entry_measure
            {
                let measure_lin = measure.to_lin()?;
                ctx.add_obligation(
                    "loop-measure-nonnegative",
                    &entry_cond,
                    Formula::le(Lin::zero(), measure_lin),
                    decreases_span,
                );
            }
            let outer_names: BTreeSet<String> = path.state.types.keys().cloned().collect();
            let mut break_paths = Vec::new();
            let mut throw_paths = Vec::new();
            let mut return_paths = Vec::new();
            let mut first_can_continue = false;

            if first_var.is_some() {
                // A lowered `do` loop enters the body unconditionally on its
                // first iteration. Check that iteration from the actual entry
                // state; later iterations use the arbitrary loop head below.
                let mut first_cond = path.cond.clone();
                first_cond.push(entry_invariant);
                let first_measure = entry_measure;
                if let Some(first_measure) = &first_measure {
                    let measure_lin = first_measure.to_lin()?;
                    ctx.add_obligation(
                        "loop-measure-nonnegative",
                        &first_cond,
                        Formula::le(Lin::zero(), measure_lin),
                        decreases_span,
                    );
                }
                let first_path = Path {
                    state: state.clone(),
                    cond: first_cond,
                    flow: Flow::Normal,
                    return_value: None,
                    return_span: None,
                    thrown_value: None,
                };
                let (first_breaks, first_throws, first_returns, can_continue) = run_loop_iteration(
                    body,
                    first_path,
                    &invariant_expr,
                    invariant_clauses,
                    first_measure.as_ref(),
                    decreases.as_deref(),
                    invariant_spans,
                    loop_span,
                    decreases_span,
                    ctx,
                )?;
                break_paths.extend(first_breaks);
                throw_paths.extend(first_throws);
                return_paths.extend(first_returns);
                first_can_continue = can_continue;
            }

            // The inductive step starts from an arbitrary loop head: all
            // variables the body assigns get fresh values, while the invariant
            // and the loop guard are assumed. For a `do` loop the first-flag is
            // already false here, so the guard is the ordinary condition.
            let run_inductive_step = first_var.is_none() || first_can_continue;
            if run_inductive_step {
                let mut body_entry_state = havoc_loop_state(&state, body, ctx)?;
                if let Some(first_var) = first_var
                    && body_entry_state.type_of(first_var) == Some(Type::Boolean)
                {
                    body_entry_state.bools.insert(first_var.clone(), BoolExpr::False);
                }
                let post_loop_state = body_entry_state.clone();
                let mut body_cond = path.cond.clone();
                let mut body_invariant = Formula::True;
                for (clause, _) in invariant_clauses {
                    let formula =
                        eval_bool(clause, &body_entry_state, &mut body_cond, ctx)?.to_formula()?;
                    body_invariant = Formula::and(body_invariant, formula);
                }
                body_cond.push(body_invariant);
                let body_condition =
                    eval_bool(cond, &body_entry_state, &mut body_cond, ctx)?.to_formula()?;
                let measure_before = if let Some(measure) = decreases {
                    Some(eval_num(measure, &body_entry_state, &mut body_cond, ctx)?)
                } else if ctx.total {
                    return Err("total loop needs @decreases".to_owned());
                } else {
                    None
                };
                if let Some(measure_before) = &measure_before {
                    let measure_lin = measure_before.to_lin()?;
                    let mut entry_cond = body_cond.clone();
                    entry_cond.push(body_condition.clone());
                    ctx.add_obligation(
                        "loop-measure-nonnegative",
                        &entry_cond,
                        Formula::le(Lin::zero(), measure_lin),
                        decreases_span,
                    );
                }
                let mut body_path = Path {
                    state: body_entry_state,
                    cond: body_cond,
                    flow: Flow::Normal,
                    return_value: None,
                    return_span: None,
                    thrown_value: None,
                };
                body_path.cond.push(body_condition);
                let (body_breaks, body_throws, body_returns, _) = run_loop_iteration(
                    body,
                    body_path,
                    &invariant_expr,
                    invariant_clauses,
                    measure_before.as_ref(),
                    decreases.as_deref(),
                    invariant_spans,
                    loop_span,
                    decreases_span,
                    ctx,
                )?;
                break_paths.extend(body_breaks);
                throw_paths.extend(body_throws);
                return_paths.extend(body_returns);

                let havoc_state = post_loop_state;
                let mut post_cond = path.cond.clone();
                let mut invariant_after = Formula::True;
                for (clause, _) in invariant_clauses {
                    let formula =
                        eval_bool(clause, &havoc_state, &mut post_cond, ctx)?.to_formula()?;
                    invariant_after = Formula::and(invariant_after, formula);
                }
                post_cond.push(invariant_after);
                let condition_after =
                    eval_bool(cond, &havoc_state, &mut post_cond, ctx)?.to_formula()?;
                post_cond.push(Formula::not(condition_after));
                out.push(Path {
                    state: havoc_state,
                    cond: post_cond,
                    flow: Flow::Normal,
                    return_value: None,
                    return_span: None,
                    thrown_value: None,
                });
            }
            let break_paths = restore_scope(break_paths, &outer_names);
            out.extend(restore_scope(throw_paths, &outer_names));
            out.extend(restore_scope(return_paths, &outer_names));
            for mut break_path in break_paths {
                break_path.flow = Flow::Normal;
                out.push(break_path);
            }
        }
        Stmt::ForOfVar { name, iterable, done, skip, body, .. } => {
            let iterable = &iterable.value;
            let Some(ty) = path.state.type_of(iterable) else {
                return Err(format!("unbound for-of iterable {iterable}"));
            };
            let sources: Vec<ForOfSource> = match ty {
                Type::NumberArray => {
                    let Some(array) = path.state.array_of(iterable) else {
                        return Err(format!("unbound array variable {iterable}"));
                    };
                    array.iter().cloned().map(ForOfSource::Number).collect()
                }
                Type::BooleanArray => {
                    let Some(array) = path.state.bool_array_of(iterable) else {
                        return Err(format!("unbound boolean array variable {iterable}"));
                    };
                    array.iter().cloned().map(ForOfSource::Boolean).collect()
                }
                Type::StringArray => {
                    let Some(array) = path.state.string_array_of(iterable) else {
                        return Err(format!("unbound string array variable {iterable}"));
                    };
                    array
                        .iter()
                        .map(|value| {
                            eval_string_expr(value, &path.state, &mut path.cond, ctx)
                                .map(ForOfSource::String)
                        })
                        .collect::<Result<_, _>>()?
                }
                Type::String => {
                    let string = concrete_string_of(&path.state, iterable)?;
                    crate::js_string::code_point_strings(&string)
                        .into_iter()
                        .map(ForOfSource::String)
                        .collect()
                }
                other => {
                    return Err(format!(
                        "for-of over {iterable} of type {other:?} is not supported"
                    ));
                }
            };
            let outer_names = path.state.types.keys().cloned().collect();
            let mut current = vec![path];
            let mut finished = Vec::new();
            for source in sources {
                let mut next = Vec::new();
                for mut path in current {
                    if path.flow != Flow::Normal {
                        finished.push(path);
                        continue;
                    }
                    let mut scratch = Vec::new();
                    let done_value =
                        eval_bool(&BoolExpr::Var(done.clone()), &path.state, &mut scratch, ctx)?;
                    if done_value == BoolExpr::True {
                        finished.push(path);
                        continue;
                    }
                    if done_value != BoolExpr::False {
                        let done = done_value.to_formula()?;
                        let mut stopped = path.clone();
                        stopped.cond.push(done.clone());
                        finished.push(stopped);
                        path.cond.push(Formula::not(done));
                    }
                    if path.state.type_of(name).is_some() {
                        return Err(format!("shadowing variable {name} is not supported"));
                    }
                    path.state.insert_bool(skip.clone(), BoolExpr::False);
                    // The snapshot already contains values. Re-evaluating them as
                    // source expressions would look up fresh call results as locals.
                    match &source {
                        ForOfSource::Number(number) => {
                            path.state.insert_num(name.clone(), number.clone());
                        }
                        ForOfSource::Boolean(boolean) => {
                            path.state.insert_bool(name.clone(), boolean.clone());
                        }
                        ForOfSource::String(string) => {
                            path.state.insert_string(name.clone(), string.clone());
                        }
                    }
                    let mut continuing = Vec::new();
                    let mut breaking = Vec::new();
                    for mut body_path in process_stmts(body, vec![path], ctx)? {
                        match body_path.flow {
                            Flow::Break => {
                                body_path.flow = Flow::Normal;
                                breaking.push(body_path);
                            }
                            Flow::Continue => {
                                body_path.flow = Flow::Normal;
                                continuing.push(body_path);
                            }
                            Flow::Jump { .. } | Flow::Normal | Flow::Throw(_) | Flow::Return => {
                                continuing.push(body_path);
                            }
                        }
                    }
                    if !breaking.is_empty() {
                        finished.extend(restore_scope(breaking, &outer_names));
                    }
                    next.extend(restore_scope(continuing, &outer_names));
                }
                if next.len() > 256 {
                    return Err("too many symbolic paths".to_owned());
                }
                current = next;
            }
            finished.extend(current);
            out.extend(finished);
        }
        Stmt::Return(expression, span) => {
            let state = path.state.clone();
            let (result, result_type) = match expression {
                Some(expression) => {
                    let (value, ty) = eval_expr(expression, &state, &mut path.cond, ctx)?;
                    (Some(value), ty)
                }
                None => (None, Type::Void),
            };
            if result_type != ctx.function.return_type {
                return Err(format!(
                    "return type mismatch: expected {:?}, got {:?}",
                    ctx.function.return_type, result_type
                ));
            }
            if let Some(result) = &result {
                match result {
                    Expr::Num(_) | Expr::Bool(_) => {}
                    Expr::Await(_) => {
                        return Err("unresolved await in return value".to_owned());
                    }
                    Expr::Call { .. } => {
                        return Err("unresolved call in return value".to_owned());
                    }
                    Expr::Var(_) => {
                        if result_type != Type::String {
                            return Err("unresolved variable in return value".to_owned());
                        }
                    }
                    Expr::Array(_) | Expr::BoolArray(_) => {
                        return Err("array return values are not supported".to_owned());
                    }
                    Expr::Record(_) | Expr::Field { .. } => {
                        return Err("object return values are not supported".to_owned());
                    }
                    Expr::StringArray(_) | Expr::StringSplit { .. } => {
                        return Err("string array return values are not supported".to_owned());
                    }
                    Expr::StringArrayIndex { .. } => {
                        return Err("unresolved string array index in return value".to_owned());
                    }
                    Expr::String(_) => {
                        if result_type != Type::String {
                            return Err("string return values are not supported".to_owned());
                        }
                    }
                    Expr::StringConcat { .. } => {
                        return Err("unresolved string concatenation in return value".to_owned());
                    }
                    Expr::StringValue(_) => {
                        return Err("unresolved string expression in return value".to_owned());
                    }
                    Expr::Index { .. } => {
                        return Err("unresolved index expression in return value".to_owned());
                    }
                    Expr::Error(_) | Expr::DynamicError(_) => {
                        return Err("new Error cannot be returned".to_owned());
                    }
                }
            }
            path.flow = Flow::Return;
            path.return_value = result;
            path.return_span = Some(*span);
            out.push(path);
        }
        Stmt::Throw(expression) => {
            let state = path.state.clone();
            let (value, ty) = eval_expr(expression, &state, &mut path.cond, ctx)?;
            path.flow = Flow::Throw(ty);
            path.thrown_value =
                if matches!(ty, Type::Number | Type::Boolean | Type::Record | Type::String) {
                    Some(value)
                } else {
                    None
                };
            out.push(path);
        }
        Stmt::Try { try_block, catch_param, catch_block, finally_block } => {
            let outer_names: BTreeSet<String> = path.state.types.keys().cloned().collect();
            ctx.try_depth += 1;
            let try_result = process_stmts(try_block, vec![path], ctx);
            ctx.try_depth -= 1;
            let try_paths = try_result?;
            let try_paths = restore_scope(try_paths, &outer_names);
            let mut after_try = Vec::new();
            for mut try_path in try_paths {
                match try_path.flow {
                    Flow::Throw(ty) => {
                        if let Some(catch_block) = catch_block {
                            let thrown_value = try_path.thrown_value.take();
                            try_path.flow = Flow::Normal;
                            if let Some(name) = catch_param {
                                if try_path.state.type_of(name).is_some() {
                                    return Err(format!(
                                        "catch parameter {name} shadows an existing variable"
                                    ));
                                }
                                match ty {
                                    Type::Number => {
                                        let value = match thrown_value {
                                            Some(Expr::Num(number)) => number,
                                            _ => NumExpr::Var(ctx.fresh("catch")),
                                        };
                                        try_path.state.insert_num(name.clone(), value);
                                    }
                                    Type::Boolean => {
                                        let value = match thrown_value {
                                            Some(Expr::Bool(boolean)) => boolean,
                                            _ => BoolExpr::Var(ctx.fresh("catch")),
                                        };
                                        try_path.state.insert_bool(name.clone(), value);
                                    }
                                    Type::Record => {
                                        let Some(Expr::Record(fields)) = thrown_value else {
                                            return Err("missing thrown object".to_owned());
                                        };
                                        let mut record = BTreeMap::new();
                                        for (key, value) in fields {
                                            let ty = match value {
                                                Expr::Num(_) => Type::Number,
                                                Expr::Bool(_) => Type::Boolean,
                                                Expr::String(_) | Expr::Var(_) => Type::String,
                                                _ => {
                                                    return Err(
                                                        "unsupported thrown field".to_owned()
                                                    );
                                                }
                                            };
                                            record.insert(key, (value, ty));
                                        }
                                        try_path.state.insert_record(name.clone(), record);
                                    }
                                    Type::String => match thrown_value {
                                        Some(Expr::String(value)) => {
                                            try_path.state.insert_string(name.clone(), value);
                                        }
                                        Some(Expr::Var(origin)) => try_path
                                            .state
                                            .insert_symbolic_string(name.clone(), origin),
                                        _ => return Err("missing thrown string".to_owned()),
                                    },
                                    Type::Void
                                    | Type::NumberArray
                                    | Type::StringArray
                                    | Type::BooleanArray => {}
                                }
                            }
                            ctx.try_depth += 1;
                            let catch_result = process_stmts(catch_block, vec![try_path], ctx);
                            ctx.try_depth -= 1;
                            let catch_paths = catch_result?;
                            after_try.extend(restore_scope(catch_paths, &outer_names));
                        } else {
                            after_try.push(try_path);
                        }
                    }
                    Flow::Jump { .. }
                    | Flow::Normal
                    | Flow::Break
                    | Flow::Continue
                    | Flow::Return => {
                        after_try.push(try_path);
                    }
                }
            }
            if finally_block.is_empty() {
                out.extend(after_try);
            } else {
                for path in after_try {
                    let original_flow = path.flow;
                    let original_return_value = path.return_value.clone();
                    let original_return_span = path.return_span;
                    let original_thrown_value = path.thrown_value.clone();
                    let mut finally_path = path;
                    finally_path.flow = Flow::Normal;
                    finally_path.return_value = None;
                    finally_path.return_span = None;
                    finally_path.thrown_value = None;
                    let finally_paths = process_stmts(finally_block, vec![finally_path], ctx)?;
                    let finally_paths = restore_scope(finally_paths, &outer_names);
                    for mut finally_path in finally_paths {
                        if finally_path.flow == Flow::Normal {
                            finally_path.flow = original_flow;
                            finally_path.return_value.clone_from(&original_return_value);
                            finally_path.return_span = original_return_span;
                            finally_path.thrown_value.clone_from(&original_thrown_value);
                        }
                        out.push(finally_path);
                    }
                }
            }
        }
        Stmt::Assert(formula, span) => {
            let state = path.state.clone();
            let formula = eval_bool(formula, &state, &mut path.cond, ctx)?.to_formula()?;
            if crate::kernel::prove_checked(&path.cond, &Formula::False).is_ok() {
                ctx.add_warning(format!(
                    "vacuous assertion on an unreachable path at line {}",
                    span.line
                ));
            }
            ctx.add_obligation("assert", &path.cond, formula.clone(), *span);
            path.cond.push(formula);
            out.push(path);
        }
        Stmt::Assume(formula, span) => {
            let state = path.state.clone();
            let formula = eval_bool(formula, &state, &mut path.cond, ctx)?.to_formula()?;
            ctx.add_axiom(format!("assume: {formula}"));
            path.cond.push(formula);
            if crate::kernel::prove_checked(&path.cond, &Formula::False).is_ok()
                && crate::kernel::prove_checked(&path.cond[..path.cond.len() - 1], &Formula::False)
                    .is_err()
            {
                let message =
                    format!("vacuous proof: inconsistent @assume at {}:{}", span.line, span.column);
                if ctx.mode == Mode::Strict {
                    ctx.errors.push(message.clone());
                }
                ctx.add_warning(message);
            }
            out.push(path);
        }
        Stmt::Expr(expression) => {
            let state = path.state.clone();
            let _ = eval_expr(expression, &state, &mut path.cond, ctx)?;
            out.push(path);
        }
        Stmt::Jump { depth, breaking } => {
            path.flow = Flow::Jump { depth: *depth, breaking: *breaking };
            out.push(path);
        }
        Stmt::Break => {
            path.flow = Flow::Break;
            out.push(path);
        }
        Stmt::Continue => {
            path.flow = Flow::Continue;
            out.push(path);
        }
        Stmt::Block(stmts) => {
            let outer_names: BTreeSet<String> = path.state.types.keys().cloned().collect();
            let paths = process_stmts(stmts, vec![path], ctx)?;
            out.extend(restore_scope(paths, &outer_names));
        }
    }
    Ok(())
}

fn restore_scope(paths: Vec<Path>, outer_names: &BTreeSet<String>) -> Vec<Path> {
    paths
        .into_iter()
        .map(|mut path| {
            path.state.nums.retain(|name, _| outer_names.contains(name));
            path.state.bools.retain(|name, _| outer_names.contains(name));
            path.state.arrays.retain(|name, _| outer_names.contains(name));
            path.state.bool_arrays.retain(|name, _| outer_names.contains(name));
            path.state.string_arrays.retain(|name, _| outer_names.contains(name));
            path.state.records.retain(|name, _| outer_names.contains(name));
            path.state.strings.retain(|name, _| outer_names.contains(name));
            path.state.symbolic_strings.retain(|name, _| outer_names.contains(name));
            path.state.types.retain(|name, _| outer_names.contains(name));
            path
        })
        .collect()
}

fn eval_expr(
    expression: &Expr,
    state: &State,
    cond: &mut Vec<Formula>,
    ctx: &mut VcContext<'_>,
) -> Result<(Expr, Type), String> {
    eval_expr_inner(expression, false, state, cond, ctx)
}

// Only the direct operand of await may be an async call. The typed
// wrappers preserve this bit, but operands and arguments start afresh.
fn eval_expr_inner(
    expression: &Expr,
    awaited: bool,
    state: &State,
    cond: &mut Vec<Formula>,
    ctx: &mut VcContext<'_>,
) -> Result<(Expr, Type), String> {
    match expression {
        Expr::Await(inner) => eval_expr_inner(inner, true, state, cond, ctx),
        Expr::Var(name) => {
            let Some(ty) = state.type_of(name) else {
                return Err(format!("unbound variable {name}"));
            };
            match ty {
                Type::Number => state
                    .nums
                    .get(name)
                    .cloned()
                    .map(|value| (Expr::Num(value), Type::Number))
                    .ok_or_else(|| format!("unbound numeric variable {name}")),
                Type::Boolean => state
                    .bools
                    .get(name)
                    .cloned()
                    .map(|value| (Expr::Bool(value), Type::Boolean))
                    .ok_or_else(|| format!("unbound boolean variable {name}")),
                Type::NumberArray => Err(format!("array variable {name} used as a value")),
                Type::StringArray => Err(format!("string array variable {name} used as a value")),
                Type::BooleanArray => Err(format!("boolean array variable {name} used as a value")),
                Type::Record => Err(format!("record variable {name} used as a value")),
                Type::String if state.symbolic_strings.contains_key(name) => {
                    Ok((Expr::Var(state.symbolic_strings[name].clone()), Type::String))
                }
                Type::String => state
                    .strings
                    .get(name)
                    .cloned()
                    .map(|value| (Expr::String(value), Type::String))
                    .ok_or_else(|| format!("unbound string variable {name}")),
                Type::Void => Err(format!("void variable {name} used as a value")),
            }
        }
        Expr::Num(number) => {
            let number = eval_num_inner(number, awaited, state, cond, ctx)?;
            Ok((Expr::Num(number), Type::Number))
        }
        Expr::Bool(boolean) => {
            let boolean = eval_bool_inner(boolean, awaited, state, cond, ctx)?;
            Ok((Expr::Bool(boolean), Type::Boolean))
        }
        Expr::Call { name, args, span } => eval_call(name, args, awaited, *span, state, cond, ctx),
        Expr::Array(elements) => {
            let mut values = Vec::with_capacity(elements.len());
            for element in elements {
                let (value, ty) = eval_expr(element, state, cond, ctx)?;
                if ty != Type::Number {
                    return Err("array elements must be numbers".to_owned());
                }
                let Expr::Num(number) = value else {
                    return Err("array elements must be numbers".to_owned());
                };
                values.push(Expr::Num(number));
            }
            Ok((Expr::Array(values), Type::NumberArray))
        }
        Expr::BoolArray(elements) => {
            let mut values = Vec::with_capacity(elements.len());
            for element in elements {
                let (value, ty) = eval_expr(element, state, cond, ctx)?;
                if ty != Type::Boolean {
                    return Err("boolean array elements must be booleans".to_owned());
                }
                let Expr::Bool(boolean) = value else {
                    return Err("boolean array elements must be booleans".to_owned());
                };
                values.push(Expr::Bool(boolean));
            }
            Ok((Expr::BoolArray(values), Type::BooleanArray))
        }
        Expr::StringArray(elements) => {
            let mut values = Vec::with_capacity(elements.len());
            for element in elements {
                let value = eval_string_expr(element, state, cond, ctx)?;
                values.push(StringExpr::Const(value));
            }
            Ok((Expr::StringArray(values), Type::StringArray))
        }
        Expr::String(value) => Ok((Expr::String(value.clone()), Type::String)),
        Expr::StringValue(expression) => {
            let value = eval_string_expr(expression, state, cond, ctx)?;
            Ok((Expr::String(value), Type::String))
        }
        Expr::StringConcat { left, right } => {
            let left = eval_string_expr(left, state, cond, ctx)?;
            let right = eval_string_expr(right, state, cond, ctx)?;
            Ok((Expr::String(format!("{left}{right}")), Type::String))
        }
        Expr::StringSplit { object, separator, limit } => {
            let object_value = eval_string_expr(object, state, cond, ctx)?;
            let mut args = vec![Expr::StringValue(Box::new(separator.clone()))];
            if let Some(limit) = limit {
                args.push(Expr::Num(limit.clone()));
            }
            let (value, ty) = eval_string_method_value(
                &object_value,
                "string expression",
                "split",
                &args,
                state,
                cond,
                ctx,
            )?;
            match (value, ty) {
                (Expr::StringArray(values), Type::StringArray) => {
                    Ok((Expr::StringArray(values), Type::StringArray))
                }
                _ => Err("string method split does not return a string array".to_owned()),
            }
        }
        Expr::StringArrayIndex { array, index } => {
            let index = &index.value;
            let (value, ty) = eval_expr(array, state, cond, ctx)?;
            let Expr::StringArray(values) = value else {
                return Err("string array index target is not a string array".to_owned());
            };
            if ty != Type::StringArray {
                return Err("string array index target is not a string array".to_owned());
            }
            if *index >= values.len() {
                return Err(format!(
                    "string array index {index} out of bounds (length {})",
                    values.len()
                ));
            }
            let value = eval_string_expr(&values[*index], state, cond, ctx)?;
            Ok((Expr::String(value), Type::String))
        }
        Expr::Index { name, index } => {
            let (name, index) = (&name.value, &index.value);
            let Some(ty) = state.type_of(name) else {
                return Err(format!("unbound variable {name}"));
            };
            match ty {
                Type::NumberArray => {
                    let Some(array) = state.array_of(name) else {
                        return Err(format!("unbound array variable {name}"));
                    };
                    if *index >= array.len() {
                        return Err(format!(
                            "array index {index} out of bounds for {name} (length {})",
                            array.len()
                        ));
                    }
                    let element = array[*index].clone();
                    let number = resolve_stored_num(&element, state, cond, ctx)?;
                    Ok((Expr::Num(number), Type::Number))
                }
                Type::String => {
                    let string = concrete_string_of(state, name)?;
                    let Some(indexed) = crate::js_string::code_unit_string(&string, *index) else {
                        return Err(format!(
                            "string index {index} out of bounds for {name} (UTF-16 length {})",
                            crate::js_string::utf16_length(&string)
                        ));
                    };
                    Ok((Expr::String(indexed), Type::String))
                }
                Type::StringArray => {
                    let Some(array) = state.string_array_of(name) else {
                        return Err(format!("unbound string array variable {name}"));
                    };
                    if *index >= array.len() {
                        return Err(format!(
                            "string array index {index} out of bounds for {name} (length {})",
                            array.len()
                        ));
                    }
                    let value = eval_string_expr(&array[*index], state, cond, ctx)?;
                    Ok((Expr::String(value), Type::String))
                }
                other => Err(format!("indexing is not supported for {name} of type {other:?}")),
            }
        }
        Expr::DynamicError(expression) => {
            let message = eval_string_expr(expression, state, cond, ctx)?;
            Ok((Expr::Error(message), Type::Void))
        }
        Expr::Error(message) => Ok((Expr::Error(message.clone()), Type::Void)),
        Expr::Record(fields) => {
            let mut evaluated = Vec::with_capacity(fields.len());
            for (field, value) in fields {
                let (value, ty) = eval_expr(value, state, cond, ctx)?;
                if !matches!(ty, Type::Number | Type::Boolean | Type::String)
                    || !matches!(
                        value,
                        Expr::Num(_) | Expr::Bool(_) | Expr::String(_) | Expr::Var(_)
                    )
                {
                    return Err(format!("record field {field} must be a scalar value"));
                }
                evaluated.push((field.clone(), value));
            }
            Ok((Expr::Record(evaluated), Type::Record))
        }
        Expr::Field { name, field } => {
            let Some(record) = state.record_of(name) else {
                return Err(format!("unbound record variable {name}"));
            };
            let Some((value, ty)) = record.get(field) else {
                return Err(format!("record {name} has no field {field}"));
            };
            Ok((value.clone(), *ty))
        }
    }
}

fn eval_num(
    expression: &NumExpr,
    state: &State,
    cond: &mut Vec<Formula>,
    ctx: &mut VcContext<'_>,
) -> Result<NumExpr, String> {
    eval_num_inner(expression, false, state, cond, ctx)
}

fn dynamic_index_membership(index: &Lin, length: usize) -> Formula {
    let mut options = (0..length)
        .map(|slot| Formula::eq(index.clone(), Lin::constant(Rat::from_i128(slot as i128))));
    match options.next() {
        None => Formula::False,
        Some(first) => options.fold(first, Formula::or),
    }
}

fn resolve_stored_num(
    expression: &NumExpr,
    state: &State,
    cond: &mut Vec<Formula>,
    ctx: &mut VcContext<'_>,
) -> Result<NumExpr, String> {
    if matches!(expression, NumExpr::Ite { .. }) {
        eval_num(expression, state, cond, ctx)
    } else {
        Ok(expression.clone())
    }
}

fn resolve_stored_bool(
    expression: &BoolExpr,
    state: &State,
    cond: &mut Vec<Formula>,
    ctx: &mut VcContext<'_>,
) -> Result<BoolExpr, String> {
    if matches!(expression, BoolExpr::Ite { .. }) {
        let mut scratch = cond.clone();
        let value = eval_bool(expression, state, &mut scratch, ctx)?;
        let extra = scratch.iter().skip(cond.len()).cloned().collect::<Vec<_>>();
        cond.extend(extra);
        Ok(value)
    } else {
        Ok(expression.clone())
    }
}

fn eval_num_inner(
    expression: &NumExpr,
    awaited: bool,
    state: &State,
    cond: &mut Vec<Formula>,
    ctx: &mut VcContext<'_>,
) -> Result<NumExpr, String> {
    match expression {
        NumExpr::Await(inner) => eval_num_inner(inner, true, state, cond, ctx),
        NumExpr::Ite { cond: condition, then_value, else_value } => {
            let condition = eval_bool(condition, state, cond, ctx)?;
            let formula = condition.to_formula()?;
            if formula == Formula::True {
                return eval_num(then_value, state, cond, ctx);
            }
            if formula == Formula::False {
                return eval_num(else_value, state, cond, ctx);
            }
            let base_len = cond.len();
            let mut then_cond = cond.clone();
            then_cond.push(formula.clone());
            let then_value = eval_num(then_value, state, &mut then_cond, ctx)?;
            let mut else_cond = cond.clone();
            else_cond.push(Formula::not(formula.clone()));
            let else_value = eval_num(else_value, state, &mut else_cond, ctx)?;
            for fact in then_cond.iter().skip(base_len + 1) {
                cond.push(Formula::implies(formula.clone(), fact.clone()));
            }
            for fact in else_cond.iter().skip(base_len + 1) {
                cond.push(Formula::implies(Formula::not(formula.clone()), fact.clone()));
            }
            let value = NumExpr::Var(ctx.fresh("ite"));
            let value_lin = value.to_lin()?;
            let then_lin = then_value.to_lin()?;
            let else_lin = else_value.to_lin()?;
            cond.push(Formula::or(
                Formula::not(formula.clone()),
                Formula::eq(value_lin.clone(), then_lin),
            ));
            cond.push(Formula::or(formula, Formula::eq(value_lin, else_lin)));
            Ok(value)
        }
        NumExpr::Decimal(_) => Err("decimal constants require @ieee754 or @nonlinear".to_owned()),
        NumExpr::Const(value) => Ok(NumExpr::Const(*value)),
        NumExpr::Var(name) => {
            state.nums.get(name).cloned().ok_or_else(|| format!("unbound numeric variable {name}"))
        }
        NumExpr::Add(left, right) => {
            let left = eval_num(left, state, cond, ctx)?;
            let right = eval_num(right, state, cond, ctx)?;
            if let (NumExpr::Const(a), NumExpr::Const(b)) = (&left, &right) {
                return a
                    .checked_add(*b)
                    .map(NumExpr::Const)
                    .ok_or_else(|| "arithmetic overflow".to_owned());
            }
            Ok(NumExpr::add(left, right))
        }
        NumExpr::Sub(left, right) => {
            let left = eval_num(left, state, cond, ctx)?;
            let right = eval_num(right, state, cond, ctx)?;
            if let (NumExpr::Const(a), NumExpr::Const(b)) = (&left, &right) {
                return a
                    .checked_sub(*b)
                    .map(NumExpr::Const)
                    .ok_or_else(|| "arithmetic overflow".to_owned());
            }
            Ok(NumExpr::sub(left, right))
        }
        NumExpr::Mul(left, right) => {
            let left = eval_num(left, state, cond, ctx)?;
            let right = eval_num(right, state, cond, ctx)?;
            if let (NumExpr::Const(a), NumExpr::Const(b)) = (&left, &right) {
                return a
                    .checked_mul(*b)
                    .map(NumExpr::Const)
                    .ok_or_else(|| "arithmetic overflow".to_owned());
            }
            Ok(NumExpr::mul(left, right))
        }
        NumExpr::Div { left, right, span } => {
            let left = eval_num(left, state, cond, ctx)?;
            let right = eval_num(right, state, cond, ctx)?;
            if ctx.check_panics || ctx.try_depth > 0 {
                let right_lin = right.to_lin()?;
                let nonzero = Formula::or(
                    Formula::lt(right_lin.clone(), Lin::zero()),
                    Formula::lt(Lin::zero(), right_lin),
                );
                ctx.add_obligation("division-by-zero", cond.as_slice(), nonzero, *span);
            }
            if let (NumExpr::Const(a), NumExpr::Const(b)) = (&left, &right) {
                if *b != 0 && a.checked_div(*b).is_none() {
                    return Err("arithmetic overflow".to_owned());
                }
                if *b != 0
                    && a.checked_rem(*b) == Some(0)
                    && let Some(quotient) = a.checked_div(*b)
                {
                    return Ok(NumExpr::Const(quotient));
                }
            }
            Ok(NumExpr::div_at(left, right, *span))
        }
        NumExpr::Neg(value) => {
            let value = eval_num(value, state, cond, ctx)?;
            if let NumExpr::Const(value) = &value {
                return value
                    .checked_neg()
                    .map(NumExpr::Const)
                    .ok_or_else(|| "arithmetic overflow".to_owned());
            }
            Ok(NumExpr::neg(value))
        }
        NumExpr::Call { name, args, span } => {
            let (value, ty) = eval_call(name, args, awaited, *span, state, cond, ctx)?;
            match (value, ty) {
                (Expr::Num(number), Type::Number) => Ok(number),
                _ => Err(format!("function {name} does not return a number")),
            }
        }
        NumExpr::Index { name, index } => {
            let (name, index) = (&name.value, &index.value);
            let Some(array) = state.array_of(name) else {
                return Err(format!("unbound array variable {name}"));
            };
            let Some(element) = array.get(*index) else {
                return Err(format!(
                    "array index {index} out of bounds for {name} (length {})",
                    array.len()
                ));
            };
            resolve_stored_num(element, state, cond, ctx)
        }
        NumExpr::DynamicIndex { name, index, span } => {
            let name = &name.value;
            let Some(array) = state.array_of(name) else {
                return Err(format!("unbound array variable {name}"));
            };
            let index_value = eval_num(index, state, cond, ctx)?;
            if let NumExpr::Const(value) = index_value {
                if value < 0 || value >= i128::try_from(array.len()).unwrap_or(i128::MAX) {
                    return Err(format!(
                        "array index {value} out of bounds for {name} (length {})",
                        array.len()
                    ));
                }
                return resolve_stored_num(&array[value as usize], state, cond, ctx);
            }
            let index_lin = index_value.to_lin()?;
            ctx.add_obligation(
                "array-index-bounds",
                cond.as_slice(),
                dynamic_index_membership(&index_lin, array.len()),
                *span,
            );
            let result = NumExpr::Var(ctx.fresh("index"));
            let result_lin = result.to_lin()?;
            for (slot, element) in array.iter().enumerate() {
                let element = resolve_stored_num(element, state, cond, ctx)?;
                let element_lin = element.to_lin()?;
                let guard =
                    Formula::eq(index_lin.clone(), Lin::constant(Rat::from_i128(slot as i128)));
                cond.push(Formula::implies(guard, Formula::eq(result_lin.clone(), element_lin)));
            }
            Ok(result)
        }
        NumExpr::Length { name } => {
            let name = &name.value;
            if let Some(array) = state.array_of(name) {
                let length =
                    i128::try_from(array.len()).map_err(|_| "array length overflow".to_owned())?;
                return Ok(NumExpr::Const(length));
            }
            if let Some(string) = state.string_of(name) {
                let length = i128::try_from(crate::js_string::utf16_length(string))
                    .map_err(|_| "string length overflow".to_owned())?;
                return Ok(NumExpr::Const(length));
            }
            if let Some(array) = state.string_array_of(name) {
                let length = i128::try_from(array.len())
                    .map_err(|_| "string array length overflow".to_owned())?;
                return Ok(NumExpr::Const(length));
            }
            if let Some(array) = state.bool_array_of(name) {
                let length = i128::try_from(array.len())
                    .map_err(|_| "boolean array length overflow".to_owned())?;
                return Ok(NumExpr::Const(length));
            }
            if let Some(origin) = state.symbolic_strings.get(name) {
                return Ok(NumExpr::StringLength(Box::new(StringExpr::Var(origin.clone()))));
            }
            Err(format!("unbound array or string variable {name}"))
        }
        NumExpr::StringLength(expression) => {
            if let StringExpr::Var(name) = expression.as_ref()
                && let Some(origin) = state.symbolic_strings.get(name)
            {
                return Ok(NumExpr::StringLength(Box::new(StringExpr::Var(origin.clone()))));
            }
            let value = eval_string_expr(expression, state, cond, ctx)?;
            let length = i128::try_from(crate::js_string::utf16_length(&value))
                .map_err(|_| "string length overflow".to_owned())?;
            Ok(NumExpr::Const(length))
        }
        NumExpr::StringMethod { object, method, args } => {
            let object_value = eval_string_expr(object, state, cond, ctx)?;
            let (value, ty) = eval_string_method_value(
                &object_value,
                "string expression",
                method,
                args,
                state,
                cond,
                ctx,
            )?;
            match (value, ty) {
                (Expr::Num(number), Type::Number) => Ok(number),
                _ => Err(format!("string method {method} does not return a number")),
            }
        }
    }
}

fn eval_bool(
    expression: &BoolExpr,
    state: &State,
    cond: &mut Vec<Formula>,
    ctx: &mut VcContext<'_>,
) -> Result<BoolExpr, String> {
    eval_bool_inner(expression, false, state, cond, ctx)
}

fn eval_bool_inner(
    expression: &BoolExpr,
    awaited: bool,
    state: &State,
    cond: &mut Vec<Formula>,
    ctx: &mut VcContext<'_>,
) -> Result<BoolExpr, String> {
    match expression {
        BoolExpr::Await(inner) => eval_bool_inner(inner, true, state, cond, ctx),
        BoolExpr::Ite { cond: condition, then_value, else_value } => {
            let condition = eval_bool(condition, state, cond, ctx)?;
            let formula = condition.to_formula()?;
            if formula == Formula::True {
                return eval_bool(then_value, state, cond, ctx);
            }
            if formula == Formula::False {
                return eval_bool(else_value, state, cond, ctx);
            }
            let base_len = cond.len();
            let mut then_cond = cond.clone();
            then_cond.push(formula.clone());
            let then_value = eval_bool(then_value, state, &mut then_cond, ctx)?;
            let mut else_cond = cond.clone();
            else_cond.push(Formula::not(formula.clone()));
            let else_value = eval_bool(else_value, state, &mut else_cond, ctx)?;
            for fact in then_cond.iter().skip(base_len + 1) {
                cond.push(Formula::implies(formula.clone(), fact.clone()));
            }
            for fact in else_cond.iter().skip(base_len + 1) {
                cond.push(Formula::implies(Formula::not(formula.clone()), fact.clone()));
            }
            let value = BoolExpr::Var(ctx.fresh("ite"));
            let value_formula = value.to_formula()?;
            let then_formula = then_value.to_formula()?;
            let else_formula = else_value.to_formula()?;
            cond.push(Formula::or(
                Formula::not(formula.clone()),
                Formula::iff(value_formula.clone(), then_formula),
            ));
            cond.push(Formula::or(formula, Formula::iff(value_formula, else_formula)));
            Ok(value)
        }
        BoolExpr::ArrayIndex { name, index } => {
            let name = &name.value;
            let Some(values) = state.bool_array_of(name) else {
                return Err(format!("unbound boolean array variable {name}"));
            };
            let Some(value) = values.get(index.value) else {
                return Err(format!(
                    "boolean array index {} out of bounds for {name} (length {})",
                    index.value,
                    values.len()
                ));
            };
            resolve_stored_bool(value, state, cond, ctx)
        }
        BoolExpr::True => Ok(BoolExpr::True),
        BoolExpr::False => Ok(BoolExpr::False),
        BoolExpr::Var(name) => {
            state.bools.get(name).cloned().ok_or_else(|| format!("unbound boolean variable {name}"))
        }
        BoolExpr::Not(value) => {
            let value = eval_bool(value, state, cond, ctx)?;
            Ok(BoolExpr::not(value))
        }
        BoolExpr::And(left, right) => {
            let left = eval_bool(left, state, cond, ctx)?;
            let left_formula = left.to_formula()?;
            if left_formula == Formula::False {
                return Ok(BoolExpr::False);
            }
            let base_len = cond.len();
            let guard = left_formula;
            let mut right_cond = cond.clone();
            let guarded = guard != Formula::True;
            if guarded {
                right_cond.push(guard.clone());
            }
            let right = eval_bool(right, state, &mut right_cond, ctx)?;
            for fact in right_cond.iter().skip(base_len + usize::from(guarded)) {
                if guarded {
                    cond.push(Formula::implies(guard.clone(), fact.clone()));
                } else {
                    cond.push(fact.clone());
                }
            }
            Ok(BoolExpr::and(left, right))
        }
        BoolExpr::Or(left, right) => {
            let left = eval_bool(left, state, cond, ctx)?;
            let left_formula = left.to_formula()?;
            if left_formula == Formula::True {
                return Ok(BoolExpr::True);
            }
            let base_len = cond.len();
            let guard = Formula::not(left_formula);
            let mut right_cond = cond.clone();
            let guarded = guard != Formula::True;
            if guarded {
                right_cond.push(guard.clone());
            }
            let right = eval_bool(right, state, &mut right_cond, ctx)?;
            for fact in right_cond.iter().skip(base_len + usize::from(guarded)) {
                if guarded {
                    cond.push(Formula::implies(guard.clone(), fact.clone()));
                } else {
                    cond.push(fact.clone());
                }
            }
            Ok(BoolExpr::or(left, right))
        }
        BoolExpr::Implies(left, right) => {
            let left = eval_bool(left, state, cond, ctx)?;
            let right = eval_bool(right, state, cond, ctx)?;
            Ok(BoolExpr::implies(left, right))
        }
        BoolExpr::Iff(left, right) => {
            let left = eval_bool(left, state, cond, ctx)?;
            let right = eval_bool(right, state, cond, ctx)?;
            Ok(BoolExpr::iff(left, right))
        }
        BoolExpr::Compare(op, left, right) => {
            let left = eval_num(left, state, cond, ctx)?;
            let right = eval_num(right, state, cond, ctx)?;
            Ok(BoolExpr::compare(*op, left, right))
        }
        BoolExpr::StringEq { left, right } => {
            let mut operand = |value: &StringExpr| -> Result<StringExpr, String> {
                if let StringExpr::Var(name) = value
                    && let Some(origin) = state.symbolic_strings.get(name)
                {
                    return Ok(StringExpr::Var(origin.clone()));
                }
                eval_string_expr(value, state, cond, ctx).map(StringExpr::Const)
            };
            let a = operand(left)?;
            let b = operand(right)?;
            let (StringExpr::Const(left), StringExpr::Const(right)) = (&a, &b) else {
                return Ok(BoolExpr::StringEq { left: a, right: b });
            };
            Ok(if crate::js_string::strings_equal(left, right) {
                BoolExpr::True
            } else {
                BoolExpr::False
            })
        }
        BoolExpr::StringMethod { object, method, args } => {
            let object_value = eval_string_expr(object, state, cond, ctx)?;
            let (value, ty) = eval_string_method_value(
                &object_value,
                "string expression",
                method,
                args,
                state,
                cond,
                ctx,
            )?;
            match (value, ty) {
                (Expr::Bool(boolean), Type::Boolean) => Ok(boolean),
                _ => Err(format!("string method {method} does not return a boolean")),
            }
        }
        BoolExpr::Call { name, args, span } => {
            let (value, ty) = eval_call(name, args, awaited, *span, state, cond, ctx)?;
            match (value, ty) {
                (Expr::Bool(boolean), Type::Boolean) => Ok(boolean),
                _ => Err(format!("function {name} does not return a boolean")),
            }
        }
        BoolExpr::DynamicIndex { name, index, span } => {
            let name = &name.value;
            let Some(array) = state.bool_array_of(name) else {
                return Err(format!("unbound boolean array variable {name}"));
            };
            let index_value = eval_num(index, state, cond, ctx)?;
            if let NumExpr::Const(value) = index_value {
                if value < 0 || value >= i128::try_from(array.len()).unwrap_or(i128::MAX) {
                    return Err(format!(
                        "boolean array index {value} out of bounds for {name} (length {})",
                        array.len()
                    ));
                }
                return resolve_stored_bool(&array[value as usize], state, cond, ctx);
            }
            let index_lin = index_value.to_lin()?;
            ctx.add_obligation(
                "array-index-bounds",
                cond.as_slice(),
                dynamic_index_membership(&index_lin, array.len()),
                *span,
            );
            let result = BoolExpr::Var(ctx.fresh("index"));
            let result_formula = result.to_formula()?;
            for (slot, element) in array.iter().enumerate() {
                let element = resolve_stored_bool(element, state, cond, ctx)?;
                let element_formula = element.to_formula()?;
                let guard =
                    Formula::eq(index_lin.clone(), Lin::constant(Rat::from_i128(slot as i128)));
                cond.push(Formula::implies(
                    guard,
                    Formula::iff(result_formula.clone(), element_formula),
                ));
            }
            Ok(result)
        }
    }
}

fn concrete_string_of(state: &State, name: &str) -> Result<String, String> {
    if state.symbolic_strings.contains_key(name) {
        return Err(format!(
            "string parameter {name} is symbolic; inspecting its value is not supported"
        ));
    }
    state.string_of(name).cloned().ok_or_else(|| format!("unbound string variable {name}"))
}

fn eval_string_expr(
    expression: &StringExpr,
    state: &State,
    cond: &mut Vec<Formula>,
    ctx: &mut VcContext<'_>,
) -> Result<String, String> {
    match expression {
        StringExpr::Await(inner) => eval_string_expr(inner, state, cond, ctx),
        StringExpr::Const(value) => Ok(value.clone()),
        StringExpr::Var(name) => concrete_string_of(state, name),
        StringExpr::Concat(left, right) => {
            let left = eval_string_expr(left, state, cond, ctx)?;
            let right = eval_string_expr(right, state, cond, ctx)?;
            Ok(format!("{left}{right}"))
        }
        StringExpr::Index { name, index } => {
            let (name, index) = (&name.value, &index.value);
            if state.type_of(name) == Some(Type::StringArray) {
                let Some(array) = state.string_array_of(name) else {
                    return Err(format!("unbound string array variable {name}"));
                };
                if *index >= array.len() {
                    return Err(format!(
                        "string array index {index} out of bounds for {name} (length {})",
                        array.len()
                    ));
                }
                return eval_string_expr(&array[*index], state, cond, ctx);
            }
            let string = concrete_string_of(state, name)?;
            let Some(indexed) = crate::js_string::code_unit_string(&string, *index) else {
                return Err(format!(
                    "string index {index} out of bounds for {name} (UTF-16 length {})",
                    crate::js_string::utf16_length(&string)
                ));
            };
            Ok(indexed)
        }
        StringExpr::ArrayIndex { array, index } => {
            let index = &index.value;
            let values = eval_string_array_expr(array, state, cond, ctx)?;
            if *index >= values.len() {
                return Err(format!(
                    "string array index {index} out of bounds (length {})",
                    values.len()
                ));
            }
            eval_string_expr(&values[*index], state, cond, ctx)
        }
        StringExpr::Method { object, method, args } => {
            let object_value = eval_string_expr(object, state, cond, ctx)?;
            let (value, ty) = eval_string_method_value(
                &object_value,
                "string expression",
                method,
                args,
                state,
                cond,
                ctx,
            )?;
            match (value, ty) {
                (Expr::String(value), Type::String) => Ok(value),
                _ => Err(format!("string method {method} does not return a string")),
            }
        }
    }
}

fn eval_string_array_expr(
    expression: &StringExpr,
    state: &State,
    cond: &mut Vec<Formula>,
    ctx: &mut VcContext<'_>,
) -> Result<Vec<StringExpr>, String> {
    match expression {
        StringExpr::Await(inner) => eval_string_array_expr(inner, state, cond, ctx),
        StringExpr::Method { object, method, args } if method == "split" => {
            let object_value = eval_string_expr(object, state, cond, ctx)?;
            let (value, ty) = eval_string_method_value(
                &object_value,
                "string expression",
                method,
                args,
                state,
                cond,
                ctx,
            )?;
            match (value, ty) {
                (Expr::StringArray(values), Type::StringArray) => Ok(values),
                _ => Err(format!("string method {method} does not return a string array")),
            }
        }
        StringExpr::ArrayIndex { array, index } => {
            let index = &index.value;
            let values = eval_string_array_expr(array, state, cond, ctx)?;
            if *index >= values.len() {
                return Err(format!(
                    "string array index {index} out of bounds (length {})",
                    values.len()
                ));
            }
            let value = eval_string_expr(&values[*index], state, cond, ctx)?;
            Ok(vec![StringExpr::Const(value)])
        }
        _ => Err("string expression is not a string array".to_owned()),
    }
}

fn eval_string_method(
    object: &str,
    method: &str,
    args: &[Expr],
    state: &State,
    cond: &mut Vec<Formula>,
    ctx: &mut VcContext<'_>,
) -> Result<(Expr, Type), String> {
    let string = concrete_string_of(state, object)?;
    eval_string_method_value(&string, object, method, args, state, cond, ctx)
}

fn eval_string_method_value(
    string: &str,
    object_label: &str,
    method: &str,
    args: &[Expr],
    state: &State,
    cond: &mut Vec<Formula>,
    ctx: &mut VcContext<'_>,
) -> Result<(Expr, Type), String> {
    if matches!(method, "charCodeAt" | "codePointAt") {
        check_arity(args, 1, 1, method)?;
        let index = number_arg(args, 0, state, cond, ctx, method)?;
        let units = crate::js_string::utf16_units(string);
        if index < 0 || index >= i128::try_from(units.len()).unwrap_or(i128::MAX) {
            return Err(format!("string method {method} index out of bounds"));
        }
        let index = index as usize;
        let unit = u32::from(units[index]);
        let value = if method == "codePointAt"
            && (0xD800..0xDC00).contains(&unit)
            && index + 1 < units.len()
            && (0xDC00..0xE000).contains(&u32::from(units[index + 1]))
        {
            0x10000 + ((unit - 0xD800) << 10) + (u32::from(units[index + 1]) - 0xDC00)
        } else {
            unit
        };
        return Ok((Expr::Num(NumExpr::Const(i128::from(value))), Type::Number));
    }
    if !string.is_ascii() {
        return Err(format!(
            "string method {method} is only supported for ASCII strings ({object_label})"
        ));
    }
    let length = i128::try_from(string.len()).map_err(|_| "string length overflow".to_owned())?;
    match method {
        "charAt" => {
            check_arity(args, 1, 1, method)?;
            let index = number_arg(args, 0, state, cond, ctx, method)?;
            let result = if index < 0 || index >= length {
                String::new()
            } else {
                (string.as_bytes()[index as usize] as char).to_string()
            };
            Ok((Expr::String(result), Type::String))
        }
        "at" => {
            check_arity(args, 1, 1, method)?;
            let index = number_arg(args, 0, state, cond, ctx, method)?;
            let index = if index < 0 { length.saturating_add(index) } else { index };
            if index < 0 || index >= length {
                return Err("string method at index out of bounds".to_owned());
            }
            let result = (string.as_bytes()[index as usize] as char).to_string();
            Ok((Expr::String(result), Type::String))
        }
        "startsWith" => {
            check_arity(args, 1, 2, method)?;
            let prefix = string_arg(args, 0, state, cond, ctx, method)?;
            let position =
                if args.len() == 2 { number_arg(args, 1, state, cond, ctx, method)? } else { 0 };
            let position = position.clamp(0, length) as usize;
            let result = string[position..].starts_with(&prefix);
            let result = if result { BoolExpr::True } else { BoolExpr::False };
            Ok((Expr::Bool(result), Type::Boolean))
        }
        "endsWith" => {
            check_arity(args, 1, 2, method)?;
            let suffix = string_arg(args, 0, state, cond, ctx, method)?;
            let end = if args.len() == 2 {
                number_arg(args, 1, state, cond, ctx, method)?
            } else {
                length
            };
            let end = end.clamp(0, length) as usize;
            let result = string[..end].ends_with(&suffix);
            let result = if result { BoolExpr::True } else { BoolExpr::False };
            Ok((Expr::Bool(result), Type::Boolean))
        }
        "includes" => {
            check_arity(args, 1, 2, method)?;
            let search = string_arg(args, 0, state, cond, ctx, method)?;
            let position =
                if args.len() == 2 { number_arg(args, 1, state, cond, ctx, method)? } else { 0 };
            let position = position.clamp(0, length) as usize;
            let result = string[position..].contains(&search);
            let result = if result { BoolExpr::True } else { BoolExpr::False };
            Ok((Expr::Bool(result), Type::Boolean))
        }
        "indexOf" => {
            check_arity(args, 1, 2, method)?;
            let search = string_arg(args, 0, state, cond, ctx, method)?;
            let position =
                if args.len() == 2 { number_arg(args, 1, state, cond, ctx, method)? } else { 0 };
            let position = position.clamp(0, length);
            let value = if search.is_empty() {
                position
            } else {
                string[position as usize..]
                    .find(&search)
                    .map_or(-1, |index| position + index as i128)
            };
            Ok((Expr::Num(NumExpr::Const(value)), Type::Number))
        }
        "lastIndexOf" => {
            check_arity(args, 1, 2, method)?;
            let search = string_arg(args, 0, state, cond, ctx, method)?;
            let position = if args.len() == 2 {
                number_arg(args, 1, state, cond, ctx, method)?
            } else {
                length
            };
            let position = position.clamp(0, length);
            let value = if search.is_empty() {
                position
            } else {
                let search_length = i128::try_from(search.len())
                    .map_err(|_| "string length overflow".to_owned())?;
                let end = position.saturating_add(search_length).min(length);
                string[..end as usize].rfind(&search).map_or(-1, |index| index as i128)
            };
            Ok((Expr::Num(NumExpr::Const(value)), Type::Number))
        }
        "toUpperCase" => {
            check_arity(args, 0, 0, method)?;
            Ok((Expr::String(string.to_ascii_uppercase()), Type::String))
        }
        "toLowerCase" => {
            check_arity(args, 0, 0, method)?;
            Ok((Expr::String(string.to_ascii_lowercase()), Type::String))
        }
        "trim" => {
            check_arity(args, 0, 0, method)?;
            Ok((Expr::String(string.trim().to_owned()), Type::String))
        }
        "trimStart" | "trimLeft" => {
            check_arity(args, 0, 0, method)?;
            Ok((Expr::String(string.trim_start().to_owned()), Type::String))
        }
        "trimEnd" | "trimRight" => {
            check_arity(args, 0, 0, method)?;
            Ok((Expr::String(string.trim_end().to_owned()), Type::String))
        }
        "substring" => {
            check_arity(args, 1, 2, method)?;
            let start = number_arg(args, 0, state, cond, ctx, method)?;
            let end = if args.len() == 2 {
                number_arg(args, 1, state, cond, ctx, method)?
            } else {
                length
            };
            let start = start.clamp(0, length) as usize;
            let end = end.clamp(0, length) as usize;
            let (start, end) = if start > end { (end, start) } else { (start, end) };
            Ok((Expr::String(string[start..end].to_owned()), Type::String))
        }
        "slice" => {
            check_arity(args, 1, 2, method)?;
            let start = number_arg(args, 0, state, cond, ctx, method)?;
            let end = if args.len() == 2 {
                number_arg(args, 1, state, cond, ctx, method)?
            } else {
                length
            };
            let normalize = |index: i128| -> usize {
                if index < 0 {
                    (length + index).max(0) as usize
                } else {
                    index.min(length) as usize
                }
            };
            let start = normalize(start);
            let end = normalize(end);
            let result = if start < end { string[start..end].to_owned() } else { String::new() };
            Ok((Expr::String(result), Type::String))
        }
        "substr" => {
            check_arity(args, 1, 2, method)?;
            let start = number_arg(args, 0, state, cond, ctx, method)?;
            let start = if start < 0 { (length + start).max(0) } else { start.min(length) };
            let count = if args.len() == 2 {
                number_arg(args, 1, state, cond, ctx, method)?
            } else {
                length - start
            };
            let result = if count <= 0 {
                String::new()
            } else {
                let end = start.saturating_add(count).min(length);
                string[start as usize..end as usize].to_owned()
            };
            Ok((Expr::String(result), Type::String))
        }
        "repeat" => {
            check_arity(args, 1, 1, method)?;
            let count = number_arg(args, 0, state, cond, ctx, method)?;
            if count < 0 {
                return Err("string method repeat expects a non-negative count".to_owned());
            }
            if count > 1000 {
                return Err("string method repeat count is too large".to_owned());
            }
            Ok((Expr::String(string.repeat(count as usize)), Type::String))
        }
        "concat" => {
            let mut result = string.to_owned();
            for index in 0..args.len() {
                let other = string_arg(args, index, state, cond, ctx, method)?;
                result.push_str(&other);
            }
            Ok((Expr::String(result), Type::String))
        }
        "replace" => {
            check_arity(args, 2, 2, method)?;
            let search = string_arg(args, 0, state, cond, ctx, method)?;
            let replacement = string_arg(args, 1, state, cond, ctx, method)?;
            let result = if let Some(index) = string.find(&search) {
                let prefix = &string[..index];
                let suffix = &string[index + search.len()..];
                let expanded = expand_replacement(&replacement, &search, prefix, suffix);
                format!("{prefix}{expanded}{suffix}")
            } else {
                string.to_owned()
            };
            Ok((Expr::String(result), Type::String))
        }
        "replaceAll" => {
            check_arity(args, 2, 2, method)?;
            let search = string_arg(args, 0, state, cond, ctx, method)?;
            let replacement = string_arg(args, 1, state, cond, ctx, method)?;
            let mut result = String::new();
            if search.is_empty() {
                for position in 0..=string.len() {
                    let prefix = &string[..position];
                    let suffix = &string[position..];
                    result.push_str(&expand_replacement(&replacement, "", prefix, suffix));
                    if position < string.len() {
                        result.push_str(&string[position..=position]);
                    }
                }
            } else {
                let mut cursor = 0;
                while let Some(relative) = string[cursor..].find(&search) {
                    let index = cursor + relative;
                    let prefix = &string[..index];
                    let suffix = &string[index + search.len()..];
                    result.push_str(&string[cursor..index]);
                    result.push_str(&expand_replacement(&replacement, &search, prefix, suffix));
                    cursor = index + search.len();
                }
                result.push_str(&string[cursor..]);
            }
            Ok((Expr::String(result), Type::String))
        }
        "split" => {
            check_arity(args, 1, 2, method)?;
            let separator = string_arg(args, 0, state, cond, ctx, method)?;
            let limit = if args.len() == 2 {
                let limit = number_arg(args, 1, state, cond, ctx, method)?;
                if limit < 0 {
                    return Err("string method split limit must be non-negative".to_owned());
                }
                if limit > 1000 {
                    return Err("string method split limit is too large".to_owned());
                }
                Some(limit as usize)
            } else {
                None
            };
            let mut parts: Vec<String> = if separator.is_empty() {
                string.chars().map(|character| character.to_string()).collect()
            } else {
                string.split(&separator).map(str::to_owned).collect()
            };
            if let Some(limit) = limit {
                parts.truncate(limit);
            }
            let values = parts.into_iter().map(StringExpr::Const).collect();
            Ok((Expr::StringArray(values), Type::StringArray))
        }
        "padStart" => {
            check_arity(args, 1, 2, method)?;
            let target = number_arg(args, 0, state, cond, ctx, method)?;
            if target < 0 {
                return Err("string method padStart target length must be non-negative".to_owned());
            }
            if target > 10000 {
                return Err("string method padStart target length is too large".to_owned());
            }
            let pad = if args.len() == 2 {
                string_arg(args, 1, state, cond, ctx, method)?
            } else {
                " ".to_owned()
            };
            if !pad.is_ascii() {
                return Err("string method padStart padding must be ASCII".to_owned());
            }
            let target = target as usize;
            if string.len() >= target || pad.is_empty() {
                return Ok((Expr::String(string.to_owned()), Type::String));
            }
            let mut prefix = String::new();
            while prefix.len() + string.len() < target {
                prefix.push_str(&pad);
            }
            prefix.truncate(target - string.len());
            prefix.push_str(string);
            Ok((Expr::String(prefix), Type::String))
        }
        "padEnd" => {
            check_arity(args, 1, 2, method)?;
            let target = number_arg(args, 0, state, cond, ctx, method)?;
            if target < 0 {
                return Err("string method padEnd target length must be non-negative".to_owned());
            }
            if target > 10000 {
                return Err("string method padEnd target length is too large".to_owned());
            }
            let pad = if args.len() == 2 {
                string_arg(args, 1, state, cond, ctx, method)?
            } else {
                " ".to_owned()
            };
            if !pad.is_ascii() {
                return Err("string method padEnd padding must be ASCII".to_owned());
            }
            let target = target as usize;
            if string.len() >= target || pad.is_empty() {
                return Ok((Expr::String(string.to_owned()), Type::String));
            }
            let mut result = string.to_owned();
            while result.len() < target {
                result.push_str(&pad);
            }
            result.truncate(target);
            Ok((Expr::String(result), Type::String))
        }
        "localeCompare" => {
            check_arity(args, 1, 1, method)?;
            let other = string_arg(args, 0, state, cond, ctx, method)?;
            if crate::js_string::strings_equal(string, &other) {
                return Ok((Expr::Num(NumExpr::Const(0)), Type::Number));
            }
            // `localeCompare` is locale-dependent for unequal strings, so do
            // not bake in an ordering; keep its result symbolic.
            let fresh = ctx.fresh("localeCompare");
            Ok((Expr::Num(NumExpr::Var(fresh)), Type::Number))
        }
        "normalize" => {
            check_arity(args, 0, 1, method)?;
            if args.len() == 1 {
                let form = string_arg(args, 0, state, cond, ctx, method)?;
                if !matches!(form.as_str(), "NFC" | "NFD" | "NFKC" | "NFKD") {
                    return Err(
                        "string method normalize expects a valid normalization form".to_owned()
                    );
                }
            }
            Ok((Expr::String(string.to_owned()), Type::String))
        }
        "toString" | "valueOf" => {
            check_arity(args, 0, 0, method)?;
            Ok((Expr::String(string.to_owned()), Type::String))
        }
        _ => Err(format!("unsupported string method {method}")),
    }
}

fn check_arity(args: &[Expr], min: usize, max: usize, method: &str) -> Result<(), String> {
    if args.len() < min || args.len() > max {
        if min == max {
            return Err(format!("string method {method} expects {min} argument(s)"));
        }
        return Err(format!("string method {method} expects {min} to {max} arguments"));
    }
    Ok(())
}

fn expand_replacement(replacement: &str, matched: &str, prefix: &str, suffix: &str) -> String {
    let mut result = String::new();
    let mut chars = replacement.chars().peekable();
    while let Some(ch) = chars.next() {
        if ch == '$' {
            match chars.peek() {
                Some('$') => {
                    chars.next();
                    result.push('$');
                }
                Some('&') => {
                    chars.next();
                    result.push_str(matched);
                }
                Some('`') => {
                    chars.next();
                    result.push_str(prefix);
                }
                Some('\'') => {
                    chars.next();
                    result.push_str(suffix);
                }
                _ => result.push('$'),
            }
        } else {
            result.push(ch);
        }
    }
    result
}

fn string_arg(
    args: &[Expr],
    index: usize,
    state: &State,
    cond: &mut Vec<Formula>,
    ctx: &mut VcContext<'_>,
    method: &str,
) -> Result<String, String> {
    let Some(arg) = args.get(index) else {
        return Err(format!("string method {method} is missing argument {}", index + 1));
    };
    let (value, ty) = eval_expr(arg, state, cond, ctx)?;
    if ty != Type::String {
        return Err(format!("string method {method} expects a string argument"));
    }
    let Expr::String(value) = value else {
        return Err(format!("string method {method} expects a string argument"));
    };
    Ok(value)
}

fn number_arg(
    args: &[Expr],
    index: usize,
    state: &State,
    cond: &mut Vec<Formula>,
    ctx: &mut VcContext<'_>,
    method: &str,
) -> Result<i128, String> {
    let Some(arg) = args.get(index) else {
        return Err(format!("string method {method} is missing argument {}", index + 1));
    };
    let (value, ty) = eval_expr(arg, state, cond, ctx)?;
    if ty != Type::Number {
        return Err(format!("string method {method} expects a numeric argument"));
    }
    let Expr::Num(number) = value else {
        return Err(format!("string method {method} expects a numeric argument"));
    };
    let NumExpr::Const(value) = number else {
        return Err(format!("string method {method} expects a constant numeric argument"));
    };
    Ok(value)
}

fn scalar_literal_expr(literal: &ScalarLiteral) -> (Expr, Type) {
    match literal {
        ScalarLiteral::Number(value) => (Expr::Num(NumExpr::Const(*value)), Type::Number),
        ScalarLiteral::Boolean(value) => {
            (Expr::Bool(if *value { BoolExpr::True } else { BoolExpr::False }), Type::Boolean)
        }
        ScalarLiteral::String(value) => (Expr::String(value.clone()), Type::String),
    }
}

fn eval_call(
    name: &str,
    args: &[Expr],
    awaited: bool,
    span: SourceSpan,
    state: &State,
    cond: &mut Vec<Formula>,
    ctx: &mut VcContext<'_>,
) -> Result<(Expr, Type), String> {
    match name {
        "Math.abs" => {
            if args.len() != 1 {
                return Err("Math.abs expects 1 argument".to_owned());
            }
            let (value, ty) = eval_expr(&args[0], state, cond, ctx)?;
            if ty != Type::Number {
                return Err("Math.abs expects a number".to_owned());
            }
            let Expr::Num(number) = value else {
                return Err("Math.abs expects a numeric argument".to_owned());
            };
            let fresh = ctx.fresh("abs");
            let result = NumExpr::Var(fresh);
            let result_lin = result.to_lin()?;
            let arg_lin = number.to_lin()?;
            let neg_arg_lin =
                arg_lin.neg().ok_or_else(|| "cannot negate Math.abs argument".to_owned())?;
            cond.push(Formula::le(Lin::zero(), result_lin.clone()));
            cond.push(Formula::or(
                Formula::eq(result_lin.clone(), arg_lin),
                Formula::eq(result_lin, neg_arg_lin),
            ));
            return Ok((Expr::Num(result), Type::Number));
        }
        "Math.min" | "Math.max" => {
            if args.len() != 2 {
                return Err(format!("{name} expects 2 arguments"));
            }
            let mut values = Vec::with_capacity(2);
            for argument in args {
                let (value, ty) = eval_expr(argument, state, cond, ctx)?;
                if ty != Type::Number {
                    return Err(format!("{name} expects numbers"));
                }
                let Expr::Num(number) = value else {
                    return Err(format!("{name} expects numeric arguments"));
                };
                values.push(number);
            }
            let fresh = ctx.fresh(if name == "Math.min" { "min" } else { "max" });
            let result = NumExpr::Var(fresh);
            let result_lin = result.to_lin()?;
            let left_lin = values[0].to_lin()?;
            let right_lin = values[1].to_lin()?;
            if name == "Math.min" {
                cond.push(Formula::le(result_lin.clone(), left_lin.clone()));
                cond.push(Formula::le(result_lin.clone(), right_lin.clone()));
            } else {
                cond.push(Formula::le(left_lin.clone(), result_lin.clone()));
                cond.push(Formula::le(right_lin.clone(), result_lin.clone()));
            }
            cond.push(Formula::or(
                Formula::eq(result_lin.clone(), left_lin),
                Formula::eq(result_lin, right_lin),
            ));
            return Ok((Expr::Num(result), Type::Number));
        }
        "Math.floor" | "Math.ceil" | "Math.round" | "Math.sign" | "Math.trunc" | "Math.sqrt"
        | "Math.cbrt" | "Math.exp" | "Math.sin" | "Math.cos" | "Math.log" | "Math.log2"
        | "Math.log10" | "Math.log1p" | "Math.atan" | "Math.asin" | "Math.acos" => {
            return eval_unary_number_call(name, args, state, cond, ctx);
        }
        "Math.atan2" | "Math.hypot" => {
            return eval_binary_number_call(name, args, state, cond, ctx);
        }
        _ => {}
    }
    if let Some((object, method)) = name.rsplit_once('.')
        && state.type_of(object) == Some(Type::String)
    {
        return eval_string_method(object, method, args, state, cond, ctx);
    }
    let callee = ctx
        .program
        .functions
        .iter()
        .find(|function| function.name == name)
        .cloned()
        .ok_or_else(|| format!("call to unknown function {name}"))?;
    if callee.arithmetic != crate::ir::Arithmetic::Kernel {
        return Err("cannot import SMT contracts into kernel arithmetic".to_owned());
    }
    if ctx.try_depth > 0 && !callee.no_throw && callee.signals.is_empty() {
        return Err(format!(
            "call to {name} inside a try statement may throw and is not supported; inline the call or move it outside try"
        ));
    }
    if callee.is_async && !awaited {
        return Err(format!("call to async function {name} must be awaited"));
    }
    if args.len() > callee.params.len() {
        return Err(format!(
            "call to {name} has {} arguments, expected {}",
            args.len(),
            callee.params.len()
        ));
    }
    let mut values = Vec::with_capacity(args.len());
    for (index, param) in callee.params.iter().enumerate() {
        if let Some(argument) = args.get(index) {
            values.push(eval_expr(argument, state, cond, ctx)?);
        } else if let Some(default) = &param.default {
            values.push(scalar_literal_expr(default));
        } else {
            return Err(format!(
                "call to {name} has {} arguments, expected {}",
                args.len(),
                callee.params.len()
            ));
        }
    }
    let mut nums = BTreeMap::new();
    let mut bools = BTreeMap::new();
    let mut strings = BTreeMap::new();
    for (param, (value, ty)) in callee.params.iter().zip(values.iter()) {
        if *ty != param.ty {
            return Err(format!(
                "argument type mismatch for {name}: expected {:?}, got {:?}",
                param.ty, ty
            ));
        }
        match param.ty {
            Type::Number => {
                let Expr::Num(number) = value else {
                    return Err(format!("expected a numeric argument for {name}"));
                };
                nums.insert(param.name.clone(), number.clone());
                nums.insert(format!("old({})", param.name), number.clone());
            }
            Type::Boolean => {
                let Expr::Bool(boolean) = value else {
                    return Err(format!("expected a boolean argument for {name}"));
                };
                bools.insert(param.name.clone(), boolean.clone());
                bools.insert(format!("old({})", param.name), boolean.clone());
            }
            Type::Void => return Err(format!("void parameter in {name}")),
            Type::NumberArray => {
                return Err(format!("array parameter in {name} is not supported"));
            }
            Type::StringArray => {
                return Err(format!("string array parameter in {name} is not supported"));
            }
            Type::BooleanArray => {
                return Err(format!("boolean array parameter in {name} is not supported"));
            }
            Type::Record => {
                return Err(format!("record parameter in {name} is not supported"));
            }
            Type::String => {
                let text = match value {
                    Expr::String(value) => StringExpr::Const(value.clone()),
                    Expr::Var(name) => StringExpr::Var(name.clone()),
                    _ => return Err(format!("expected a string argument for {name}")),
                };
                strings.insert(param.name.clone(), text.clone());
                strings.insert(format!("old({})", param.name), text);
            }
        }
    }
    let callee_trusted = callee.trusted;
    let callee_declared = is_declared(&callee);
    let callee_unverified = !callee_trusted && !callee_declared;
    if ctx.total {
        if callee_unverified {
            return Err(format!("total function calls unverified function {name}"));
        }
        if !callee.total {
            return Err(format!("total function calls non-total function {name}"));
        }
    }
    if ctx.never_panics {
        if callee_unverified {
            return Err(format!("never_panics function calls unverified function {name}"));
        }
        if !callee.never_panics && !callee.total {
            return Err(format!("never_panics function calls function {name} that may panic"));
        }
    }
    if (!ctx.function.signals.is_empty() || ctx.try_depth > 0 || ctx.no_throw)
        && !callee.no_throw
        && (!ctx.no_throw || !callee.signals.is_empty())
    {
        if callee_unverified || callee.signals.is_empty() {
            return Err(format!("@signals requires a @signals or @no_throw contract on {name}"));
        }
        // Overapproximate exceptional exits independently of normal postconditions.
        let payload = NumExpr::Var(ctx.fresh("exception"));
        let mut exceptional = cond.clone();
        let mut bindings = nums.clone();
        bindings.insert("exception".to_owned(), payload.clone());
        for (signal, _) in &callee.signals {
            exceptional.push(signal.subst(&bindings, &bools).to_formula()?);
        }
        ctx.exceptional_exits.push(Path {
            state: state.clone(),
            cond: exceptional,
            flow: Flow::Throw(Type::Number),
            thrown_value: Some(Expr::Num(payload)),
            return_value: None,
            return_span: None,
        });
    }
    if ctx.no_throw {
        if callee_unverified {
            return Err(format!("no_throw function calls unverified function {name}"));
        }
        if !callee.no_throw && callee.signals.is_empty() {
            return Err(format!("no_throw function calls function {name} that may throw"));
        }
    }
    if callee_trusted {
        ctx.add_axiom(format!("trusted function {name}: requires/ensures"));
    }
    if callee_unverified {
        if ctx.mode == Mode::Strict {
            return Err(format!("call to unverified function {name} in strict mode"));
        }
        ctx.add_warning(format!("call to unverified function {name}; no contract is assumed"));
    }
    for (index, requires) in callee.requires.iter().enumerate() {
        let formula = requires.bind_strings(&strings).subst(&nums, &bools).to_formula()?;
        let clause_span = callee.requires_spans.get(index).copied();
        let clause_module_path = clause_span.and_then(|_| callee.module_path.clone());
        ctx.add_obligation_with_clause(
            "call-requires",
            cond.as_slice(),
            formula,
            span,
            clause_span,
            clause_module_path,
        );
    }
    let caller_name = ctx.function.name.clone();
    if is_recursive_call(ctx.program, &caller_name, &callee.name) {
        if ctx.function.decreases.is_none() {
            return Err(format!(
                "recursive function {caller_name} is not supported without a function-level @decreases"
            ));
        }
        let Some(caller_entry) = ctx.decreases_entry.clone() else {
            return Err(format!("function @decreases for {caller_name} could not be evaluated"));
        };
        let Some(callee_decreases) = callee.decreases.as_ref() else {
            return Err(format!(
                "recursive call to {name} requires a function-level @decreases on {name}"
            ));
        };
        let callee_measure = callee_decreases.subst(&nums);
        let callee_lin = callee_measure.to_lin()?;
        let nonnegative = Formula::le(Lin::zero(), callee_lin.clone());
        let nonnegative_span = callee.decreases_span;
        let nonnegative_module = nonnegative_span.and_then(|_| callee.module_path.clone());
        ctx.add_obligation_with_clause(
            "call-decreases-nonnegative",
            cond.as_slice(),
            nonnegative,
            span,
            nonnegative_span,
            nonnegative_module,
        );
        let callee_next = callee_lin
            .add(&Lin::constant(Rat::ONE))
            .ok_or_else(|| "arithmetic overflow while checking recursive decrease".to_owned())?;
        let decreases = Formula::le(callee_next, caller_entry);
        let decreases_span = ctx.function.decreases_span;
        let decreases_module = decreases_span.and_then(|_| ctx.function.module_path.clone());
        ctx.add_obligation_with_clause(
            "call-decreases",
            cond.as_slice(),
            decreases,
            span,
            decreases_span,
            decreases_module,
        );
    }
    if callee.return_type == Type::Void {
        if !callee.ensures.is_empty() {
            return Err(format!("ensures on void function {name} is not supported"));
        }
        return Ok((Expr::Bool(BoolExpr::True), Type::Void));
    }
    let fresh = ctx.fresh("call");
    let mut ens_nums = nums;
    let mut ens_bools = bools;
    match callee.return_type {
        Type::Number => {
            ens_nums.insert("result".to_owned(), NumExpr::Var(fresh.clone()));
        }
        Type::Boolean => {
            ens_bools.insert("result".to_owned(), BoolExpr::Var(fresh.clone()));
        }
        Type::String => {
            strings.insert("result".to_owned(), StringExpr::Var(fresh.clone()));
        }
        Type::Void => {}
        Type::NumberArray => {
            return Err(format!("array return type in {name} is not supported"));
        }
        Type::StringArray => {
            return Err(format!("string array return type in {name} is not supported"));
        }
        Type::BooleanArray => {
            return Err(format!("boolean array return type in {name} is not supported"));
        }
        Type::Record => {
            return Err(format!("record return type in {name} is not supported"));
        }
    }
    for ensures in &callee.ensures {
        let formula = ensures.bind_strings(&strings).subst(&ens_nums, &ens_bools).to_formula()?;
        cond.push(formula);
    }
    match callee.return_type {
        Type::Number => Ok((Expr::Num(NumExpr::Var(fresh)), Type::Number)),
        Type::Boolean => Ok((Expr::Bool(BoolExpr::Var(fresh)), Type::Boolean)),
        Type::Void => Ok((Expr::Bool(BoolExpr::True), Type::Void)),
        Type::NumberArray => Err(format!("array return type in {name} is not supported")),
        Type::StringArray => Err(format!("string array return type in {name} is not supported")),
        Type::BooleanArray => Err(format!("boolean array return type in {name} is not supported")),
        Type::Record => Err(format!("record return type in {name} is not supported")),
        Type::String => Ok((Expr::Var(fresh), Type::String)),
    }
}

fn eval_unary_number_call(
    name: &str,
    args: &[Expr],
    state: &State,
    cond: &mut Vec<Formula>,
    ctx: &mut VcContext<'_>,
) -> Result<(Expr, Type), String> {
    if args.len() != 1 {
        return Err(format!("{name} expects 1 argument"));
    }
    let (value, ty) = eval_expr(&args[0], state, cond, ctx)?;
    if ty != Type::Number {
        return Err(format!("{name} expects a number"));
    }
    let Expr::Num(number) = value else {
        return Err(format!("{name} expects a numeric argument"));
    };
    let prefix = match name {
        "Math.floor" => "floor",
        "Math.ceil" => "ceil",
        "Math.round" => "round",
        "Math.sign" => "sign",
        "Math.trunc" => "trunc",
        "Math.sqrt" => "sqrt",
        "Math.cbrt" => "cbrt",
        "Math.exp" => "exp",
        "Math.sin" => "sin",
        "Math.cos" => "cos",
        "Math.log" => "log",
        "Math.log2" => "log2",
        "Math.log10" => "log10",
        "Math.log1p" => "log1p",
        "Math.atan" => "atan",
        "Math.asin" => "asin",
        "Math.acos" => "acos",
        _ => "math",
    };
    let fresh = ctx.fresh(prefix);
    let result = NumExpr::Var(fresh);
    let result_lin = result.to_lin()?;
    let arg_lin = number.to_lin()?;
    let zero = Lin::zero();
    let one = Lin::constant(Rat::from_i128(1));
    let minus_one = Lin::constant(Rat::from_i128(-1));
    let two_lin = Lin::constant(Rat::from_i128(2));
    let minus_two = Lin::constant(Rat::from_i128(-2));
    let four = Lin::constant(Rat::from_i128(4));
    match name {
        "Math.floor" => {
            cond.push(Formula::le(result_lin.clone(), arg_lin.clone()));
            let result_plus_one =
                result_lin.add(&one).ok_or_else(|| "cannot add to Math.floor result".to_owned())?;
            cond.push(Formula::lt(arg_lin, result_plus_one));
        }
        "Math.ceil" => {
            cond.push(Formula::le(arg_lin.clone(), result_lin.clone()));
            let arg_plus_one =
                arg_lin.add(&one).ok_or_else(|| "cannot add to Math.ceil argument".to_owned())?;
            cond.push(Formula::lt(result_lin, arg_plus_one));
        }
        "Math.round" => {
            let two = Rat::from_i128(2);
            let two_result =
                result_lin.scale(two).ok_or_else(|| "cannot scale Math.round result".to_owned())?;
            let two_arg =
                arg_lin.scale(two).ok_or_else(|| "cannot scale Math.round argument".to_owned())?;
            let two_arg_minus_one = two_arg
                .sub(&one)
                .ok_or_else(|| "cannot subtract from Math.round argument".to_owned())?;
            let two_arg_plus_one =
                two_arg.add(&one).ok_or_else(|| "cannot add to Math.round argument".to_owned())?;
            cond.push(Formula::le(two_arg_minus_one, two_result.clone()));
            cond.push(Formula::le(two_result, two_arg_plus_one));
        }
        "Math.sign" => {
            cond.push(Formula::or(
                Formula::or(
                    Formula::eq(result_lin.clone(), minus_one.clone()),
                    Formula::eq(result_lin.clone(), zero.clone()),
                ),
                Formula::eq(result_lin.clone(), one.clone()),
            ));
            cond.push(Formula::implies(
                Formula::lt(zero.clone(), arg_lin.clone()),
                Formula::eq(result_lin.clone(), one),
            ));
            cond.push(Formula::implies(
                Formula::lt(arg_lin.clone(), zero.clone()),
                Formula::eq(result_lin.clone(), minus_one),
            ));
            cond.push(Formula::implies(
                Formula::eq(arg_lin, zero.clone()),
                Formula::eq(result_lin, zero),
            ));
        }
        "Math.trunc" => {
            let result_plus_one =
                result_lin.add(&one).ok_or_else(|| "cannot add to Math.trunc result".to_owned())?;
            let arg_plus_one =
                arg_lin.add(&one).ok_or_else(|| "cannot add to Math.trunc argument".to_owned())?;
            cond.push(Formula::implies(
                Formula::le(zero.clone(), arg_lin.clone()),
                Formula::and(
                    Formula::le(result_lin.clone(), arg_lin.clone()),
                    Formula::lt(arg_lin.clone(), result_plus_one),
                ),
            ));
            cond.push(Formula::implies(
                Formula::lt(arg_lin.clone(), zero),
                Formula::and(
                    Formula::le(arg_lin, result_lin.clone()),
                    Formula::lt(result_lin, arg_plus_one),
                ),
            ));
        }
        "Math.sqrt" => {
            cond.push(Formula::implies(
                Formula::le(zero.clone(), arg_lin),
                Formula::le(zero, result_lin),
            ));
        }
        "Math.cbrt" => {
            cond.push(Formula::implies(
                Formula::le(zero.clone(), arg_lin.clone()),
                Formula::le(zero.clone(), result_lin.clone()),
            ));
            cond.push(Formula::implies(
                Formula::le(arg_lin, zero.clone()),
                Formula::le(result_lin, zero),
            ));
        }
        "Math.exp" => {
            cond.push(Formula::lt(zero, result_lin));
        }
        "Math.sin" | "Math.cos" => {
            cond.push(Formula::le(minus_one, result_lin.clone()));
            cond.push(Formula::le(result_lin, one));
        }
        "Math.log" | "Math.log2" | "Math.log10" => {
            cond.push(Formula::implies(
                Formula::le(one.clone(), arg_lin.clone()),
                Formula::le(zero.clone(), result_lin.clone()),
            ));
            cond.push(Formula::implies(
                Formula::and(Formula::lt(zero.clone(), arg_lin.clone()), Formula::le(arg_lin, one)),
                Formula::le(result_lin, zero),
            ));
        }
        "Math.log1p" => {
            cond.push(Formula::implies(
                Formula::le(zero.clone(), arg_lin.clone()),
                Formula::le(zero.clone(), result_lin.clone()),
            ));
            cond.push(Formula::implies(
                Formula::and(
                    Formula::lt(minus_one, arg_lin.clone()),
                    Formula::le(arg_lin, zero.clone()),
                ),
                Formula::le(result_lin, zero),
            ));
        }
        "Math.atan" => {
            cond.push(Formula::lt(minus_two, result_lin.clone()));
            cond.push(Formula::lt(result_lin, two_lin));
        }
        "Math.asin" => {
            cond.push(Formula::le(minus_two, result_lin.clone()));
            cond.push(Formula::le(result_lin, two_lin));
        }
        "Math.acos" => {
            cond.push(Formula::le(zero, result_lin.clone()));
            cond.push(Formula::le(result_lin, four));
        }
        _ => return Err(format!("unsupported unary Math built-in {name}")),
    }
    Ok((Expr::Num(result), Type::Number))
}

fn eval_binary_number_call(
    name: &str,
    args: &[Expr],
    state: &State,
    cond: &mut Vec<Formula>,
    ctx: &mut VcContext<'_>,
) -> Result<(Expr, Type), String> {
    if args.len() != 2 {
        return Err(format!("{name} expects 2 arguments"));
    }
    let mut values = Vec::with_capacity(2);
    for argument in args {
        let (value, ty) = eval_expr(argument, state, cond, ctx)?;
        if ty != Type::Number {
            return Err(format!("{name} expects numbers"));
        }
        let Expr::Num(number) = value else {
            return Err(format!("{name} expects numeric arguments"));
        };
        values.push(number);
    }
    let prefix = match name {
        "Math.atan2" => "atan2",
        "Math.hypot" => "hypot",
        _ => "math",
    };
    let fresh = ctx.fresh(prefix);
    let result = NumExpr::Var(fresh);
    let result_lin = result.to_lin()?;
    let first_lin = values[0].to_lin()?;
    let second_lin = values[1].to_lin()?;
    let zero = Lin::zero();
    let four = Lin::constant(Rat::from_i128(4));
    let minus_four = Lin::constant(Rat::from_i128(-4));
    match name {
        "Math.atan2" => {
            cond.push(Formula::le(minus_four, result_lin.clone()));
            cond.push(Formula::le(result_lin, four));
        }
        "Math.hypot" => {
            let neg_first =
                first_lin.neg().ok_or_else(|| "cannot negate Math.hypot argument".to_owned())?;
            let neg_second =
                second_lin.neg().ok_or_else(|| "cannot negate Math.hypot argument".to_owned())?;
            cond.push(Formula::le(zero, result_lin.clone()));
            cond.push(Formula::le(first_lin, result_lin.clone()));
            cond.push(Formula::le(neg_first, result_lin.clone()));
            cond.push(Formula::le(second_lin, result_lin.clone()));
            cond.push(Formula::le(neg_second, result_lin));
        }
        _ => return Err(format!("unsupported binary Math built-in {name}")),
    }
    Ok((Expr::Num(result), Type::Number))
}

pub(super) fn assigned_vars(stmts: &[Stmt]) -> BTreeSet<String> {
    let mut names = BTreeSet::new();
    for stmt in stmts {
        match stmt {
            Stmt::Let { name, .. } | Stmt::Assign { name, .. } => {
                names.insert(name.clone());
            }
            Stmt::AssignIndex { name, .. } | Stmt::AssignDynamicIndex { name, .. } => {
                names.insert(name.value.clone());
            }
            Stmt::ArrayCopy { destination, .. } => {
                names.insert(destination.clone());
            }
            Stmt::ArrayPush { name, destination, .. }
            | Stmt::ArrayPop { name, destination, .. } => {
                names.insert(name.value.clone());
                if let Some(destination) = destination {
                    names.insert(destination.clone());
                }
            }
            Stmt::If { then_branch, else_branch, .. } => {
                names.extend(assigned_vars(then_branch));
                names.extend(assigned_vars(else_branch));
            }
            Stmt::While { body, .. } => {
                names.extend(assigned_vars(body));
            }
            Stmt::ForOfVar { name, body, .. } => {
                names.insert(name.clone());
                names.extend(assigned_vars(body));
            }
            Stmt::Try { try_block, catch_block, finally_block, .. } => {
                names.extend(assigned_vars(try_block));
                if let Some(catch_block) = catch_block {
                    names.extend(assigned_vars(catch_block));
                }
                names.extend(assigned_vars(finally_block));
            }
            Stmt::Block(stmts) => {
                names.extend(assigned_vars(stmts));
            }
            Stmt::Return(..)
            | Stmt::Throw(_)
            | Stmt::Assert(..)
            | Stmt::Assume(..)
            | Stmt::Expr(_)
            | Stmt::Jump { .. }
            | Stmt::Break
            | Stmt::Continue => {}
        }
    }
    names
}

pub(crate) fn collect_calls(stmts: &[Stmt]) -> BTreeSet<String> {
    let mut calls = BTreeSet::new();
    for stmt in stmts {
        match stmt {
            Stmt::Let { value, .. }
            | Stmt::Assign { value, .. }
            | Stmt::AssignIndex { value, .. } => {
                collect_calls_expr(value, &mut calls);
            }
            Stmt::AssignDynamicIndex { index, value, .. } => {
                collect_calls_num(index, &mut calls);
                collect_calls_expr(value, &mut calls);
            }
            Stmt::ArrayPush { value, .. } => collect_calls_expr(value, &mut calls),
            Stmt::If { cond, then_branch, else_branch } => {
                collect_calls_bool(cond, &mut calls);
                calls.extend(collect_calls(then_branch));
                calls.extend(collect_calls(else_branch));
            }
            Stmt::While { cond, decreases, invariant_clauses, first_var: _, body, .. } => {
                collect_calls_bool(cond, &mut calls);
                for (invariant, _) in invariant_clauses {
                    collect_calls_bool(invariant, &mut calls);
                }
                if let Some(decreases) = decreases {
                    collect_calls_num(decreases, &mut calls);
                }
                calls.extend(collect_calls(body));
            }
            Stmt::ForOfVar { body, .. } => {
                calls.extend(collect_calls(body));
            }
            Stmt::Try { try_block, catch_block, finally_block, .. } => {
                calls.extend(collect_calls(try_block));
                if let Some(catch_block) = catch_block {
                    calls.extend(collect_calls(catch_block));
                }
                calls.extend(collect_calls(finally_block));
            }
            Stmt::Block(stmts) => {
                calls.extend(collect_calls(stmts));
            }
            Stmt::Return(Some(expression), _)
            | Stmt::Expr(expression)
            | Stmt::Throw(expression) => {
                collect_calls_expr(expression, &mut calls);
            }
            Stmt::Assert(formula, _) | Stmt::Assume(formula, _) => {
                collect_calls_bool(formula, &mut calls);
            }
            Stmt::ArrayCopy { .. }
            | Stmt::ArrayPop { .. }
            | Stmt::Jump { .. }
            | Stmt::Break
            | Stmt::Continue
            | Stmt::Return(None, _) => {}
        }
    }
    calls
}

fn collect_calls_expr(expression: &Expr, calls: &mut BTreeSet<String>) {
    match expression {
        Expr::Await(inner) => collect_calls_expr(inner, calls),
        Expr::Call { name, args, .. } => {
            calls.insert(name.clone());
            for argument in args {
                collect_calls_expr(argument, calls);
            }
        }
        Expr::Num(number) => collect_calls_num(number, calls),
        Expr::Bool(boolean) => collect_calls_bool(boolean, calls),
        Expr::Array(elements) | Expr::BoolArray(elements) => {
            for element in elements {
                collect_calls_expr(element, calls);
            }
        }
        Expr::Record(fields) => {
            for (_, value) in fields {
                collect_calls_expr(value, calls);
            }
        }
        Expr::StringArray(elements) => {
            for element in elements {
                collect_calls_string_expr(element, calls);
            }
        }
        Expr::StringConcat { left, right } => {
            collect_calls_string_expr(left, calls);
            collect_calls_string_expr(right, calls);
        }
        Expr::StringSplit { object, separator, limit } => {
            collect_calls_string_expr(object, calls);
            collect_calls_string_expr(separator, calls);
            if let Some(limit) = limit {
                collect_calls_num(limit, calls);
            }
        }
        Expr::StringArrayIndex { array, .. } => collect_calls_expr(array, calls),
        Expr::DynamicError(expression) | Expr::StringValue(expression) => {
            collect_calls_string_expr(expression, calls);
        }
        Expr::Field { .. }
        | Expr::Var(_)
        | Expr::String(_)
        | Expr::Index { .. }
        | Expr::Error(_) => {}
    }
}

fn collect_calls_num(expression: &NumExpr, calls: &mut BTreeSet<String>) {
    match expression {
        NumExpr::DynamicIndex { index, .. } => collect_calls_num(index, calls),
        NumExpr::Decimal(_)
        | NumExpr::Const(_)
        | NumExpr::Var(_)
        | NumExpr::Index { .. }
        | NumExpr::Length { .. } => {}
        NumExpr::StringLength(expression) => collect_calls_string_expr(expression, calls),
        NumExpr::StringMethod { object, args, .. } => {
            collect_calls_string_expr(object, calls);
            for argument in args {
                collect_calls_expr(argument, calls);
            }
        }
        NumExpr::Add(left, right)
        | NumExpr::Sub(left, right)
        | NumExpr::Mul(left, right)
        | NumExpr::Div { left, right, .. } => {
            collect_calls_num(left, calls);
            collect_calls_num(right, calls);
        }
        NumExpr::Await(value) | NumExpr::Neg(value) => collect_calls_num(value, calls),
        NumExpr::Call { name, args, .. } => {
            calls.insert(name.clone());
            for argument in args {
                collect_calls_expr(argument, calls);
            }
        }
        NumExpr::Ite { cond, then_value, else_value } => {
            collect_calls_bool(cond, calls);
            collect_calls_num(then_value, calls);
            collect_calls_num(else_value, calls);
        }
    }
}

fn collect_calls_bool(expression: &BoolExpr, calls: &mut BTreeSet<String>) {
    match expression {
        BoolExpr::DynamicIndex { index, .. } => collect_calls_num(index, calls),
        BoolExpr::True | BoolExpr::False | BoolExpr::Var(_) | BoolExpr::ArrayIndex { .. } => {}
        BoolExpr::StringEq { left, right } => {
            collect_calls_string_expr(left, calls);
            collect_calls_string_expr(right, calls);
        }
        BoolExpr::StringMethod { object, args, .. } => {
            collect_calls_string_expr(object, calls);
            for argument in args {
                collect_calls_expr(argument, calls);
            }
        }
        BoolExpr::Await(value) | BoolExpr::Not(value) => collect_calls_bool(value, calls),
        BoolExpr::And(left, right)
        | BoolExpr::Or(left, right)
        | BoolExpr::Implies(left, right)
        | BoolExpr::Iff(left, right) => {
            collect_calls_bool(left, calls);
            collect_calls_bool(right, calls);
        }
        BoolExpr::Compare(_, left, right) => {
            collect_calls_num(left, calls);
            collect_calls_num(right, calls);
        }
        BoolExpr::Call { name, args, .. } => {
            calls.insert(name.clone());
            for argument in args {
                collect_calls_expr(argument, calls);
            }
        }
        BoolExpr::Ite { cond, then_value, else_value } => {
            collect_calls_bool(cond, calls);
            collect_calls_bool(then_value, calls);
            collect_calls_bool(else_value, calls);
        }
    }
}

fn collect_calls_string_expr(expression: &StringExpr, calls: &mut BTreeSet<String>) {
    match expression {
        StringExpr::Const(_) | StringExpr::Var(_) | StringExpr::Index { .. } => {}
        StringExpr::Await(inner) => collect_calls_string_expr(inner, calls),
        StringExpr::ArrayIndex { array, .. } => collect_calls_string_expr(array, calls),
        StringExpr::Concat(left, right) => {
            collect_calls_string_expr(left, calls);
            collect_calls_string_expr(right, calls);
        }
        StringExpr::Method { object, args, .. } => {
            collect_calls_string_expr(object, calls);
            for argument in args {
                collect_calls_expr(argument, calls);
            }
        }
    }
}
