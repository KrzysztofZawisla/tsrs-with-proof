# Comparing the proof modes with LemmaScript

This review compares the local tsrs proof implementation (based on `93f8a74e` with
the induction and protocol changes) with the source, tests and specifications in
[LemmaScript at c1e8116](https://github.com/midspiral/LemmaScript/tree/c1e81164d2233379e67e2ba4d910b7a801cfbf8c). The LemmaScript backends were not run.
The examples below describe the verification subsets, independent of the constructs
accepted by each TypeScript parser.

## What changes a proof

| Question | LemmaScript | tsrs with proof |
| --- | --- | --- |
| Who checks the proof? | Generates Dafny or Lean 4 with Velvet 2. A developer can supply additional proofs. See the [backend workflow](https://github.com/midspiral/LemmaScript/blob/c1e81164d2233379e67e2ba4d910b7a801cfbf8c/README.md) and [proof additions checker](https://github.com/midspiral/LemmaScript/blob/c1e81164d2233379e67e2ba4d910b7a801cfbf8c/tools/src/dafny-proof-additions.ts). | The default [kernel](../crates/tsrs_proof/src/kernel.rs) rechecks proof terms. [Certificate replay and caching](../crates/tsrs_proof/src/cache.rs) work without Dafny or Lean. The optional [SMT backend](../crates/tsrs_proof/src/smt.rs) trusts Z3 and cannot issue a kernel certificate. |
| Can a client state a property of all elements? | [Quantifiers, ghost state and named pure functions](https://github.com/midspiral/LemmaScript/blob/c1e81164d2233379e67e2ba4d910b7a801cfbf8c/SPEC.md) support relationships between inputs, outputs and intermediate states. [Array sum](https://github.com/midspiral/LemmaScript/blob/c1e81164d2233379e67e2ba4d910b7a801cfbf8c/examples/arraySum.ts) uses a named prefix sum in the invariant. | The [formula parser](../crates/tsrs_proof/src/contracts.rs) covers scalar conditions, old values, selected string operations and limited heap projections. [Bounded quantifiers, predicates and numeric ghost state](../crates/tsrs_proof/tests/fixtures/specs.ts) cover finite ranges. [Symbolic collections](PROOF.md#symbolic-collection-inputs-and-unbounded-quantifiers) add unbounded integer and value quantifiers using Z3. |
| Can a write through one reference be seen through another? | [The model](https://github.com/midspiral/LemmaScript/blob/c1e81164d2233379e67e2ba4d910b7a801cfbf8c/MODEL.md) generally uses value updates and structural equality for records and collections. The [live alias pass](https://github.com/midspiral/LemmaScript/blob/c1e81164d2233379e67e2ba4d910b7a801cfbf8c/tools/src/alias-check-pass.ts) rejects conflicting writes. Dafny classes are an exception to the value model. | Local [heap graphs](../crates/tsrs_proof/tests/fixtures/heap.ts) represent shared identity and cycles. [SMT lists](../crates/tsrs_proof/tests/fixtures/induction.ts) can grow with the iteration count. [Symbolic effects](PROOF.md#shared-records-callbacks-and-calls) share a heap across same-file calls, local Proxy traps and mutating traversals. Recursive calls use induction over a decreasing measure. |
| What if the value is absent? | [Typed narrowing](https://github.com/midspiral/LemmaScript/blob/c1e81164d2233379e67e2ba4d910b7a801cfbf8c/tools/src/narrow.ts), [checked projections](https://github.com/midspiral/LemmaScript/blob/c1e81164d2233379e67e2ba4d910b7a801cfbf8c/tools/src/checked-reads.ts) and [write-back paths](https://github.com/midspiral/LemmaScript/blob/c1e81164d2233379e67e2ba4d910b7a801cfbf8c/tools/src/place-lowering.ts) handle nullable data, optional values and discriminants. | The verifier checks array indices and nullable heap addresses. Optional heap links distinguish `undefined` and `null`. Finite records read missing fields as `undefined`. |
| What data and algorithms fit? | [The subset](https://github.com/midspiral/LemmaScript/blob/c1e81164d2233379e67e2ba4d910b7a801cfbf8c/SUBSET.md) includes `bigint`, typed array parameters, optionals, discriminated unions, higher-order array operations and mutable Map/Set operations. Backend coverage differs. | [Finite specialization](../crates/tsrs_proof/tests/fixtures/finite.ts) covers mutable local Map/Set, array callbacks and tagged unions with boolean inputs. [Symbolic inputs](../crates/tsrs_proof/tests/fixtures/collections.ts) support open arrays, Map and Set with shared references. The Rust compiler also supplies type checking, JS emission and editor diagnostics. |
| Does rounding matter? | [Number design](https://github.com/midspiral/LemmaScript/blob/c1e81164d2233379e67e2ba4d910b7a801cfbf8c/DESIGN_NUMBERS.md) describes binary64 as a proposal. The implemented model uses mathematical integers and reals. | [Symbolic binary64](../crates/tsrs_proof/tests/fixtures/solver.ts) covers basic arithmetic, signed zero, infinities and NaN. Nonlinear real mode remains idealized. |
| What happens on an exception or suspension? | [Extraction](https://github.com/midspiral/LemmaScript/blob/c1e81164d2233379e67e2ba4d910b7a801cfbf8c/tools/src/extract.ts) unwraps async functions without suspension. [The subset](https://github.com/midspiral/LemmaScript/blob/c1e81164d2233379e67e2ba4d910b7a801cfbf8c/SUBSET.md) treats supported throws as unreachable. | Numeric exceptional contracts, selected catch/finally control flow, [awaited steps](../crates/tsrs_proof/tests/fixtures/protocol.ts) and [FIFO jobs](../crates/tsrs_proof/tests/fixtures/microtasks.ts) have explicit models. Arbitrary host scheduling and iterator cleanup can be exercised through [runtime checks](PROOF.md#runtime-checks-for-native-protocols), which establish no static theorem. |

## Implementation in tsrs

1. [Differential generation](../tools/fuzz/proof.mjs) compares Node execution, strict postconditions and instrumented JS.
2. [Typed access paths](../crates/tsrs_proof/src/lower/finite.rs) preserve allocation identity through local aliases and writes. The finite evaluator complements symbolic heap verification.
3. [Specification expansion](../crates/tsrs_proof/src/contracts.rs) supports closed predicates and bounded quantifiers. Ghost state is lowered to fresh locals.
4. [Trust comparison](../tools/proof-trust.mjs) reports changes in the assumptions and coverage of each function.
5. [Lean 4 export](../crates/tsrs_proof/src/lean.rs) emits kernel obligations for independent proof work. It does not import proof terms.

See [usage and limits](PROOF.md#typed-local-data-and-finite-specialization).

The main compatibility risk is object identity. Replacing a shared object with two
functional copies would change the result of a write through one alias followed by a
read through the other. The same applies to treating an awaited promise as its payload
before earlier queued reactions run. Keep both cases in differential tests.
