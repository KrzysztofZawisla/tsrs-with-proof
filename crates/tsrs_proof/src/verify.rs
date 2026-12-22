//! High-level file verification and report formatting.

use std::collections::BTreeMap;
use std::fmt::Write;

use serde::Serialize;

use crate::cache::CertificateCache;
use crate::compiler::ProofCompilerOptions;
use crate::ir::{Program, SourceSpan};
use crate::vc::{
    FunctionStatus, Mode, ProgramReport, certificate_for_function, verify_program,
    verify_program_with_cache,
};

/// Which stage rejected or reported a diagnostic.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum DiagnosticKind {
    Checker,
    Lowering,
    Proof,
}

/// A categorized diagnostic from one of the three verification stages.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ProofDiagnostic {
    pub kind: DiagnosticKind,
    pub message: String,
    #[serde(default)]
    pub span: Option<SourceSpan>,
}

/// One function's coverage in the explicit trusted-base report.
#[derive(Clone, Debug, Serialize)]
pub struct TrustedBaseEntry {
    pub source_hash: Option<String>,
    pub arithmetic: crate::ir::Arithmetic,
    pub function: String,
    pub module_path: Option<String>,
    pub status: FunctionStatus,
    pub core_validated: bool,
    pub assumptions: Vec<String>,
}

/// What the proof pipeline assumes beyond kernel-checked obligations.
#[derive(Clone, Debug, Serialize)]
pub struct TrustedBaseReport {
    pub compiler_and_emitter_trusted: bool,
    pub javascript_engine_trusted: bool,
    pub notes: Vec<String>,
    pub functions: Vec<TrustedBaseEntry>,
}

fn collect_assumptions(stmts: &[crate::ir::Stmt], out: &mut Vec<String>) {
    use crate::ir::Stmt;
    for stmt in stmts {
        match stmt {
            Stmt::Assume(expr, _) => out.push(format!("@assume {expr:?}")),
            Stmt::If { then_branch, else_branch, .. } => {
                collect_assumptions(then_branch, out);
                collect_assumptions(else_branch, out);
            }
            Stmt::Block(body) | Stmt::While { body, .. } | Stmt::ForOfVar { body, .. } => {
                collect_assumptions(body, out);
            }
            Stmt::Try { try_block, catch_block, finally_block, .. } => {
                collect_assumptions(try_block, out);
                collect_assumptions(catch_block.as_deref().unwrap_or_default(), out);
                collect_assumptions(finally_block, out);
            }
            _ => {}
        }
    }
}

/// Build an explicit description of the trusted base and coverage per function.
pub fn trusted_base_report(program: &Program, report: &ProgramReport) -> TrustedBaseReport {
    let mut functions = Vec::new();
    for function in &program.functions {
        let status = report
            .functions
            .iter()
            .find(|entry| entry.name == function.name)
            .map_or(FunctionStatus::Unverified, |entry| entry.status);
        let core_validated =
            report.core.iter().any(|entry| entry.function == function.name && entry.verified);
        let mut assumptions = Vec::new();
        if function.trusted {
            assumptions.push("trusted contract is assumed as an axiom".to_owned());
        } else if function.arithmetic != crate::ir::Arithmetic::Kernel {
            assumptions.push(
                "External Z3 verdict. No kernel certificate or core translation validation."
                    .to_owned(),
            );
        } else if core_validated {
            assumptions.push("core-to-bytecode translation validated".to_owned());
        } else {
            match crate::core::from_function(function) {
                Err(crate::core::CoreError::Unsupported(reason)) => assumptions
                    .push(format!("not covered by core translation validation: {reason}")),
                Err(crate::core::CoreError::Failed(reason)) => {
                    assumptions.push(format!("core translation validation failed: {reason}"));
                }
                Ok(_) => assumptions.push(
                    "core translation validation is not active or did not verify this function"
                        .to_owned(),
                ),
            }
        }
        if function.arithmetic == crate::ir::Arithmetic::Collections {
            if function.is_async {
                assumptions.push("partial correctness at async completion, external jobs may mutate shared storage but preserve modeled object kinds and standard builtins, no liveness guarantee".into());
            }
            if function
                .collection_query
                .as_ref()
                .is_some_and(|queries| queries.iter().any(|q| q.contains(";@schedule ")))
            {
                if function.total {
                    assumptions.push("native Promise settlement under continuous dispatch of ready tasks or registered events, boolean fulfillment or null rejection, no fairness between sources".into());
                }
                assumptions.push("fresh isolated task queue with ready task sources and registered event names, synchronous callbacks, FIFO per source with microtask priority or invariant induction over arbitrary event traces".into());
            }
            assumptions.push("ordinary mutable collections, input records with writable configurable data properties and Object.prototype unless an ordinary extensible prototype graph is declared, standard builtins, opaqueCode assumes synchronous return or throw with standard builtins preserved, opaque synchronous calls preserve modeled object kinds and input representation and satisfy external @requires premises, no resource exhaustion".to_owned());
        }
        if function.finite {
            assumptions.push(
                "finite specialization assumes standard builtins and boolean inputs".to_owned(),
            );
        }
        collect_assumptions(&function.body, &mut assumptions);
        functions.push(TrustedBaseEntry {
            source_hash: function.source_hash.clone(),
            arithmetic: function.arithmetic,
            function: function.name.clone(),
            module_path: function.module_path.clone(),
            status,
            core_validated,
            assumptions,
        });
    }
    TrustedBaseReport {
        compiler_and_emitter_trusted: true,
        javascript_engine_trusted: true,
        notes: vec![
            "the normal tsrs checker and emitter are trusted".to_owned(),
            "the JavaScript engine and runtime are trusted".to_owned(),
            "record allocation identities, scalar type erasure, finite generator expansion, polynomial normalization and closed IEEE-754 evaluation are trusted front-end steps".to_owned(),
            "async proofs cover resolved values and modeled rejections only. They exclude scheduling, I/O and general thenables".to_owned(),
            "core translation validation covers the scalar expression subset; arrays, strings, loops, calls, async and runtime instrumentation rely on the normal checker/emitter or runtime checks".to_owned(),
        ],
        functions,
    }
}

/// Type-check with the normal `tsrs` checker, then lower and verify.
pub fn verify_source(file_name: &str, source: &str, mode: Mode) -> Result<ProgramReport, String> {
    verify_source_with_program(file_name, source, mode).map(|(_, report)| report)
}

/// Type-check and verify with explicit proof compiler options.
pub fn verify_source_with_options(
    file_name: &str,
    source: &str,
    mode: Mode,
    options: &ProofCompilerOptions,
) -> Result<ProgramReport, String> {
    verify_source_with_program_with_options(file_name, source, mode, options)
        .map(|(_, report)| report)
}

/// Type-check with the normal `tsrs` checker, then lower and verify, returning
/// the lowered program as well.
pub fn verify_source_with_program(
    file_name: &str,
    source: &str,
    mode: Mode,
) -> Result<(Program, ProgramReport), String> {
    verify_source_with_program_with_options(
        file_name,
        source,
        mode,
        &ProofCompilerOptions::default(),
    )
}

/// Like [`verify_source_with_program`] with explicit proof compiler options.
pub fn verify_source_with_program_with_options(
    file_name: &str,
    source: &str,
    mode: Mode,
    options: &ProofCompilerOptions,
) -> Result<(Program, ProgramReport), String> {
    let program =
        crate::compiler::with_checked_source_options(file_name, source, options, |file| {
            crate::lower::lower_source_file(file)
        })?;
    let report = verify_program(&program, mode);
    Ok((program, report))
}

/// Cached variant of [`verify_source_with_program_with_options`]: valid
/// cached certificates skip proof search, and successful misses are stored.
pub fn verify_source_with_program_with_options_cached(
    file_name: &str,
    source: &str,
    mode: Mode,
    options: &ProofCompilerOptions,
    cache: &CertificateCache,
) -> Result<(Program, ProgramReport), String> {
    let program =
        crate::compiler::with_checked_source_options(file_name, source, options, |file| {
            crate::lower::lower_source_file(file)
        })?;
    let report = verify_program_with_cache(&program, mode, cache);
    populate_cache(&program, &report, mode, cache);
    Ok((program, report))
}

/// Alias for [`verify_source_with_program`].
pub fn verify_source_checked(
    file_name: &str,
    source: &str,
    mode: Mode,
) -> Result<(Program, ProgramReport), String> {
    verify_source_with_program(file_name, source, mode)
}

/// Like [`verify_source_with_program`], but returns checker and lowering
/// failures as categorized diagnostics. Proof failures remain in the report.
pub fn verify_source_diagnostics(
    file_name: &str,
    source: &str,
    mode: Mode,
) -> Result<(Program, ProgramReport), Vec<ProofDiagnostic>> {
    verify_source_diagnostics_with_options(
        file_name,
        source,
        mode,
        &ProofCompilerOptions::default(),
    )
}

/// Like [`verify_source_diagnostics`] with explicit proof compiler options.
pub fn verify_source_diagnostics_with_options(
    file_name: &str,
    source: &str,
    mode: Mode,
    options: &ProofCompilerOptions,
) -> Result<(Program, ProgramReport), Vec<ProofDiagnostic>> {
    let program =
        crate::compiler::with_checked_source_options(file_name, source, options, |file| {
            crate::lower::lower_source_file(file)
        })
        .map_err(|message| {
            let kind = if message.contains("error TS") {
                DiagnosticKind::Checker
            } else {
                DiagnosticKind::Lowering
            };
            vec![ProofDiagnostic { kind, message, span: None }]
        })?;
    let report = verify_program(&program, mode);
    Ok((program, report))
}

/// Collect proof-stage diagnostics from a verification report.
pub fn proof_diagnostics(report: &ProgramReport) -> Vec<ProofDiagnostic> {
    let mut diagnostics = Vec::new();
    for function in &report.functions {
        for obligation in &function.obligations {
            if !obligation.proved {
                let detail =
                    obligation.error.as_deref().map_or(String::new(), |error| format!(": {error}"));
                let clause = clause_location(function, obligation)
                    .map_or(String::new(), |location| format!("; clause at {location}"));
                diagnostics.push(ProofDiagnostic {
                    kind: DiagnosticKind::Proof,
                    message: match &function.module_path {
                        Some(path) => format!(
                            "{}:{}:{}: {} obligation failed: {}{clause}{detail}",
                            path,
                            obligation.line,
                            obligation.column,
                            obligation.name,
                            obligation.goal
                        ),
                        None => format!(
                            "{}:{}:{}: {} obligation failed: {}{clause}{detail}",
                            function.name,
                            obligation.line,
                            obligation.column,
                            obligation.name,
                            obligation.goal
                        ),
                    },
                    span: Some(obligation.span),
                });
            }
        }
        for error in &function.errors {
            if is_obligation_error(function, error) {
                continue;
            }
            diagnostics.push(ProofDiagnostic {
                kind: DiagnosticKind::Proof,
                message: match &function.module_path {
                    Some(path) => format!(
                        "{}:{}:{}: {}: {error}",
                        path, function.span.line, function.span.column, function.name
                    ),
                    None => format!("{}: {error}", function.name),
                },
                span: Some(function.span),
            });
        }
    }
    diagnostics
}

/// Read, type-check with the normal `tsrs` checker, lower and verify a file.
pub fn verify_file(path: &str, mode: Mode) -> Result<ProgramReport, String> {
    let source =
        std::fs::read_to_string(path).map_err(|error| format!("cannot read {path}: {error}"))?;
    verify_source(path, &source, mode)
}

/// Read, type-check, lower and verify a file with explicit compiler options.
pub fn verify_file_with_options(
    path: &str,
    mode: Mode,
    options: &ProofCompilerOptions,
) -> Result<ProgramReport, String> {
    let source =
        std::fs::read_to_string(path).map_err(|error| format!("cannot read {path}: {error}"))?;
    verify_source_with_options(path, &source, mode, options)
}

/// One source file of a multi-file proof project.
#[derive(Clone, Debug)]
pub struct ProjectFile {
    pub path: String,
    pub source: String,
}

/// Verified multi-file project with its flattened program and entry exports.
#[derive(Clone, Debug)]
pub struct VerifiedProject {
    pub entry: String,
    /// Entry module export name (including `default`) to canonical function.
    pub exports: BTreeMap<String, String>,
    pub program: Program,
    pub report: ProgramReport,
}

/// Type-check and verify a multi-file project with relative named imports and
/// exports.
///
/// Compiler options (target, module, lib, strictness) apply to the whole
/// project; `options.file_path` is ignored in favour of `entry`.
pub fn verify_project(
    files: &[ProjectFile],
    entry: &str,
    mode: Mode,
    options: &ProofCompilerOptions,
) -> Result<ProgramReport, String> {
    verify_project_with_program(files, entry, mode, options).map(|(_, report)| report)
}

/// Like [`verify_project`], also returning the flattened checked program.
pub fn verify_project_with_program(
    files: &[ProjectFile],
    entry: &str,
    mode: Mode,
    options: &ProofCompilerOptions,
) -> Result<(Program, ProgramReport), String> {
    verify_project_outcome(files, entry, mode, options)
        .map(|outcome| (outcome.program, outcome.report))
}

/// Verify a project and return the flattened program together with entry
/// export mappings.
pub fn verify_project_outcome(
    files: &[ProjectFile],
    entry: &str,
    mode: Mode,
    options: &ProofCompilerOptions,
) -> Result<VerifiedProject, String> {
    let sources: Vec<(String, String)> =
        files.iter().map(|file| (file.path.clone(), file.source.clone())).collect();
    let (program, exports) =
        crate::compiler::with_checked_project_sources(&sources, entry, options, |sources| {
            crate::lower::lower_module_project(sources, entry)
        })?;
    let report = verify_program(&program, mode);
    Ok(VerifiedProject { entry: entry.to_owned(), exports, program, report })
}

/// Cached variant of [`verify_project_outcome`].
pub fn verify_project_outcome_with_cache(
    files: &[ProjectFile],
    entry: &str,
    mode: Mode,
    options: &ProofCompilerOptions,
    cache: &CertificateCache,
) -> Result<VerifiedProject, String> {
    let sources: Vec<(String, String)> =
        files.iter().map(|file| (file.path.clone(), file.source.clone())).collect();
    let (program, exports) =
        crate::compiler::with_checked_project_sources(&sources, entry, options, |sources| {
            crate::lower::lower_module_project(sources, entry)
        })?;
    let report = verify_program_with_cache(&program, mode, cache);
    populate_cache(&program, &report, mode, cache);
    Ok(VerifiedProject { entry: entry.to_owned(), exports, program, report })
}

fn populate_cache(program: &Program, report: &ProgramReport, mode: Mode, cache: &CertificateCache) {
    for (index, function) in program.functions.iter().enumerate() {
        if report.functions.get(index).map(|function| function.status)
            != Some(FunctionStatus::Verified)
            || cache.has_valid_entry(function, program, mode)
        {
            continue;
        }
        if let Ok(certificate) = certificate_for_function(function, program, mode) {
            let _ = cache.store(function, program, mode, &certificate);
        }
    }
}

/// Like [`verify_source_diagnostics`] for a multi-file project.
pub fn verify_project_diagnostics(
    files: &[ProjectFile],
    entry: &str,
    mode: Mode,
    options: &ProofCompilerOptions,
) -> Result<(Program, ProgramReport), Vec<ProofDiagnostic>> {
    verify_project_with_program(files, entry, mode, options).map_err(|message| {
        let kind = if message.contains("error TS") {
            DiagnosticKind::Checker
        } else {
            DiagnosticKind::Lowering
        };
        vec![ProofDiagnostic { kind, message, span: None }]
    })
}

/// Verify a project and emit one instrumented JavaScript bundle. Entry-module
/// exports are re-exported under their source names.
pub fn emit_project_js(
    files: &[ProjectFile],
    entry: &str,
    mode: Mode,
    options: &ProofCompilerOptions,
) -> Result<String, String> {
    let outcome = verify_project_outcome(files, entry, mode, options)?;
    if outcome.report.has_failures() {
        return Err(format!(
            "not emitting JavaScript because project verification failed:\n{}",
            format_report(&outcome.report)
        ));
    }
    let mut bundle_functions = outcome.program.functions.clone();
    for function in &mut bundle_functions {
        function.exported = false;
        function.default = false;
    }
    let bundle = Program { functions: bundle_functions };
    let typescript = crate::ast_emit::emit_ts_with_exports(&bundle, &outcome.exports)?;
    crate::compiler::emit_js_with_options(entry, &typescript, options)
}

/// Alias for [`verify_file`].
pub fn verify_file_checked(path: &str, mode: Mode) -> Result<ProgramReport, String> {
    verify_file(path, mode)
}

/// Format a report for the command line.
pub fn format_report(report: &ProgramReport) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "proof mode: {:?}; verified: {}; trusted: {}; unverified: {}; failed: {}",
        report.mode,
        report.verified_count(),
        report.trusted_count(),
        report.unverified_count(),
        report.failed_count()
    );
    for function in &report.functions {
        let label = function_report_label(function);
        let _ = writeln!(out, "{label}: {:?}", function.status);
        for obligation in &function.obligations {
            let status = if obligation.proved { "ok" } else { "FAILED" };
            let clause = clause_location(function, obligation)
                .map_or(String::new(), |location| format!("; clause at {location}"));
            if let Some(path) = &function.module_path {
                let _ = writeln!(
                    out,
                    "  {} [{}] {}:{}:{}: {}{clause}",
                    obligation.name,
                    status,
                    path,
                    obligation.line,
                    obligation.column,
                    obligation.goal
                );
            } else {
                let _ = writeln!(
                    out,
                    "  {} [{}] line {}:{}: {}{clause}",
                    obligation.name, status, obligation.line, obligation.column, obligation.goal
                );
            }
            if let Some(error) = &obligation.error {
                let _ = writeln!(out, "    error: {error}");
            }
            if !obligation.proved {
                for assumption in &obligation.context {
                    let _ = writeln!(out, "    assumption: {assumption}");
                }
            }
        }
        for error in &function.errors {
            if is_obligation_error(function, error) {
                continue;
            }
            if let Some(path) = &function.module_path {
                let _ = writeln!(
                    out,
                    "  error: {}:{}:{}: {}: {error}",
                    path, function.span.line, function.span.column, function.name
                );
            } else {
                let _ = writeln!(out, "  error: {error}");
            }
        }
        for warning in &function.warnings {
            let _ = writeln!(out, "  warning: {warning}");
        }
        for axiom in &function.axioms {
            let _ = writeln!(out, "  axiom: {axiom}");
        }
    }
    for core in &report.core {
        let _ = writeln!(
            out,
            "core {}: verified={} code_len={} paths={}",
            core.function, core.verified, core.code_len, core.paths
        );
    }
    out
}

fn function_report_label(function: &crate::vc::FunctionReport) -> String {
    match &function.module_path {
        Some(path) => match &function.source_name {
            Some(source) if source != &function.name => {
                format!("{path}:{source} ({})", function.name)
            }
            _ => format!("{path}:{}", function.name),
        },
        None => function.name.clone(),
    }
}

fn clause_location(
    function: &crate::vc::FunctionReport,
    obligation: &crate::vc::ObligationReport,
) -> Option<String> {
    let clause_span = obligation.clause_span?;
    match obligation.clause_module_path.as_deref().or(function.module_path.as_deref()) {
        Some(path) => Some(format!("{path}:{}:{}", clause_span.line, clause_span.column)),
        None => Some(format!("line {}:{}", clause_span.line, clause_span.column)),
    }
}

fn is_obligation_error(function: &crate::vc::FunctionReport, error: &str) -> bool {
    function.obligations.iter().any(|obligation| {
        !obligation.proved
            && obligation
                .error
                .as_deref()
                .is_some_and(|failure| error == format!("{}: {failure}", obligation.name))
    })
}
