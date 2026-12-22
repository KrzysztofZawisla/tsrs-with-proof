//! Gradual verification and proof-carrying compilation for tsrs.
//!
//! The crate is deliberately split into a small trusted kernel and untrusted
//! front ends:
//!
//! * [`kernel`] checks proof terms in the default arithmetic mode.
//! * Opt-in SMT modes trust an external Z3 decision and do not issue certificates.
//! * [`contracts`] reads `@requires`/`@ensures`/`@invariant` annotations from
//!   TypeScript source text.
//! * [`lower`] lowers a small TypeScript subset into [`ir`].
//! * [`vc`] generates proof obligations and searches for proof terms.
//! * [`core`] contains a tiny expression language, a bytecode compiler and a
//!   translation-validation proof for that compiler.
//! * [`verify`] ties the pieces together for gradual verification.

pub mod analysis;
mod ast_emit;
pub mod cache;
pub mod cli;
pub mod compiler;
pub mod contracts;
pub mod core;
pub mod ir;
pub mod js;
mod js_string;
pub mod kernel;
pub mod lean;
pub mod lower;
mod mutations;
mod names;
pub mod quality;
mod refactor;
mod smt;
pub mod vc;
pub mod verify;
