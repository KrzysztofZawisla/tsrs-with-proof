//! High-level file verification and report formatting.

use std::collections::BTreeMap;
use std::fmt::Write;

use crate::compiler::ProofCompilerOptions;
use crate::ir::Program;
use crate::vc::{Mode, ProgramReport, verify_program};

/// Which stage rejected or reported a diagnostic.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DiagnosticKind {
    Checker,
    Lowering,
    Proof,
}

/// A categorized diagnostic from one of the three verification stages.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProofDiagnostic {
    pub kind: DiagnosticKind,
    pub message: String,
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
            vec![ProofDiagnostic { kind, message }]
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
        vec![ProofDiagnostic { kind, message }]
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
