//! Instrumented TypeScript and JavaScript emission entry points.
//!
//! Runtime instrumentation is constructed from the proof IR as synthetic
//! TypeScript AST nodes in [`crate::ast_emit`] and printed by the standard
//! compiler printer; the normal checker and emitter then handle the result.

use crate::ir::Program;

/// Emit an instrumented TypeScript program with runtime contract checks.
///
/// The normal `tsrs` emitter turns this source into JavaScript; the proof
/// command uses it so the final output comes from the normal emitter.
pub fn emit_ts(program: &Program) -> Result<String, String> {
    crate::ast_emit::emit_ts(program)
}

/// Emit instrumented JavaScript for the verified subset.
pub fn emit_js(program: &Program) -> Result<String, String> {
    let typescript = emit_ts(program)?;
    crate::compiler::emit_js("proof.ts", &typescript)
}
