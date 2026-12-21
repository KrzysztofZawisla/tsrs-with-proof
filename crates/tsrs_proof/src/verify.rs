//! High-level file verification and report formatting.

use std::fmt::Write;

use crate::ir::Program;
use crate::lower::lower_source;
use crate::vc::{Mode, ProgramReport, verify_program};

/// Lower and verify a source string.
pub fn verify_source(file_name: &str, source: &str, mode: Mode) -> Result<ProgramReport, String> {
    verify_source_with_program(file_name, source, mode).map(|(_, report)| report)
}

/// Lower and verify a source string, returning the lowered program as well.
pub fn verify_source_with_program(
    file_name: &str,
    source: &str,
    mode: Mode,
) -> Result<(Program, ProgramReport), String> {
    let program = lower_source(file_name, source)?;
    let report = verify_program(&program, mode);
    Ok((program, report))
}

/// Read, lower and verify a file.
pub fn verify_file(path: &str, mode: Mode) -> Result<ProgramReport, String> {
    let source =
        std::fs::read_to_string(path).map_err(|error| format!("cannot read {path}: {error}"))?;
    verify_source(path, &source, mode)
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
        let _ = writeln!(out, "{}: {:?}", function.name, function.status);
        for obligation in &function.obligations {
            let status = if obligation.proved { "ok" } else { "FAILED" };
            let _ = writeln!(
                out,
                "  {} [{}] line {}: {}",
                obligation.name, status, obligation.line, obligation.goal
            );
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
            let _ = writeln!(out, "  error: {error}");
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
