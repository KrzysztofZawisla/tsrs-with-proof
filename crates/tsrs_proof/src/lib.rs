//! Gradual verification and proof-carrying compilation for tsrs.
//!
//! The crate is deliberately split into a small trusted kernel and untrusted
//! front ends:
//!
//! * [`kernel`] checks proof terms. It is the only part whose verdict is
//!   trusted.
//! * [`contracts`] reads `@requires`/`@ensures`/`@invariant` annotations from
//!   TypeScript source text.
//! * [`lower`] lowers a small TypeScript subset into [`ir`].
//! * [`vc`] generates proof obligations and searches for proof terms.
//! * [`core`] contains a tiny expression language, a bytecode compiler and a
//!   translation-validation proof for that compiler.
//! * [`verify`] ties the pieces together for gradual verification.

pub mod cli;
pub mod contracts;
pub mod core;
pub mod ir;
pub mod js;
pub mod kernel;
pub mod lower;
pub mod vc;
pub mod verify;
