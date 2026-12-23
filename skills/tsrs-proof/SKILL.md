---
name: tsrs-proof
description: Use when writing or checking TypeScript contracts with tsrs-with-proof, diagnosing failed proofs, inferring specifications, using Z3, replaying counterexamples, measuring coverage, comparing APIs, or verifying refactors.
---

# Verify TypeScript with tsrs-with-proof

Identify the property, the inputs it must hold for, and the assumptions it depends on. Run examples from the fork root. For a consumer project, substitute the path to its local build of this fork. Documentation paths are relative to the fork root.

## Check a first contract

If the binary is missing, run `cargo build --profile dev -p tsrs_cli -p tsrs_testrunner`. Check the installation against a repository fixture.

```sh
target/debug/tsrs --proof --proof-mode strict crates/tsrs_proof/tests/fixtures/async.ts
```

The first function distinguishes the caller's obligation from the guarantee about the resolved value of a Promise.

```ts
// @requires x >= 0
// @ensures result == old(x) + 1
// @total
export async function increment(x: number): Promise<number> {
  return (await x) + 1;
}
```

Replace `input.ts` with the file under review. Start with `gradual` for partially annotated code. In `strict` mode every function must be verified or explicitly marked `@trusted`. Mode `off` disables verification.

```sh
target/debug/tsrs --proof --proof-mode gradual --proof-quality --proof-coverage input.ts
target/debug/tsrs --proof --proof-list-obligations input.ts
target/debug/tsrs --proof --proof-trusted-base input.ts
target/debug/tsrs --proof --proof-infer input.ts
target/debug/tsrs --proof --proof-strength input.ts
```

Distinguish TypeScript diagnostics, unsupported constructs, failed obligations, and inconclusive solver results. Locate the clause and execution path behind each obligation. Check that the premises are feasible. Compare inferred candidates with the intended API and verify the explicit contract. Preserve the original guarantee when fixing an implementation. Adding `@assume` or `@trusted` changes the trust base.

## Select a model

Consult the relevant section of `docs/PROOF.md` and the closest example in `crates/tsrs_proof/tests/fixtures/`.

| Property | What to check |
| --- | --- |
| Numbers | The default mathematical model abstracts away JS rounding. Use `@ieee754` for NaN, infinities and signed zero. For nonlinear real arithmetic, see `@nonlinear` and `solver.ts`. |
| Loops and recursion | State an `@invariant` and check initialization and preservation. For termination, prove a nonnegative `@decreases` measure drops. See `progress.ts` and `inductive-effects.ts`. |
| Heap and collections | Distinguish reference identity, field equality and disjoint regions. In `@collections` use `separated(a,b)` for modeled edges. Constrain effects with `@reads`, `@modifies` and `@preserves`. Check alias behavior in `graph-effects.ts`. |
| Proxies and exceptions | Specify normal results and `@signals` over `exception`. Account for mutations before a throw. See `proxy-completions.ts`. |
| Async | Choose a local queue, `@schedule` or an explicit state model. See `thenables.ts` and `schedules.ts`. For LTL and schedule comparisons, read “Concrete graph and temporal checks” in `docs/PROOF.md`. State the bounds and budget. |

For SMT examples, configure Z3 in the current PowerShell session. Skip installation if the package is already present.

```powershell
npm install --prefix target/proof-tools --ignore-scripts --no-save z3-solver@4.15.4
$env:TSRS_PROOF_Z3 = (Resolve-Path target/proof-tools/node_modules/z3-solver).Path
target/debug/tsrs --proof --proof-mode strict crates/tsrs_proof/tests/fixtures/progress.ts
```

On POSIX use `export TSRS_PROOF_Z3="$PWD/target/proof-tools/node_modules/z3-solver"`.

## Extract a model from checked source

Run `node tools/proof-model.mjs input.ts --entry run --args '[true]'` for one input. Use `--all-booleans` to enumerate required Boolean parameters. For a closed module Worker launcher omit arguments. Inspect `kind`, the identity references, FIFO events and promise outcomes, or the worker graph and `completion` verdict. An extracted trace is evidence for one execution. A successful extraction can still report a blocked worker or a rejected promise. For model limits and data reconstruction see “Derive models from TypeScript” in `docs/PROOF.md`.

## Check projects, CI policy and API changes

Adjust the source directory and entry module. Consult `docs/proof/quality.md` when interpreting results. Replace the illustrative 80% threshold with the project's requirement.

```sh
target/debug/tsrs --proof --proof-project-root src --proof-discover src/index.ts --proof-cache-dir target/proof-cache --proof-jobs 4 --proof-quality --proof-coverage --proof-json
target/debug/tsrs --proof --proof-project-root src --proof-discover src/index.ts --proof-public --proof-strict-coverage --proof-min-coverage 80 --proof-reject-vacuous
```

- Ordinary coverage can include conditional proofs. Check transitive dependencies, including private helpers. When policy forbids assumptions, add `--proof-no-assumptions --proof-no-trusted`.
- `--proof-timeout-ms` and `--proof-memory-mb` apply per solver invocation. Account for concurrent processes and Node/WASM overhead.
- Add `--proof-api-save target/v1.json` to the project command on the baseline revision. Preserve the file outside the changing tree or as a CI artifact. Use `--proof-api-check target/v1.json` with the same entry point on the candidate revision.
- For two files run `target/debug/tsrs --proof --proof-equivalent before.ts after.ts --proof-json`. For standalone working tree changes use `target/debug/tsrs --proof-refactor --base HEAD --proof-json`. Add `--proof-project-root src src/index.ts` to compare linked closures. For two committed revisions supply the intended `--base` and `--head` in project mode. Read `passed` and all rows together. A `dependent` caller relies on its callees.

## Reproduce the evidence

```sh
target/debug/tsrs --proof --proof-save-certificates target/basic.json crates/tsrs_proof/tests/fixtures/basic.ts
target/debug/tsrs --proof --proof-replay-certificates target/basic.json crates/tsrs_proof/tests/fixtures/basic.ts
node tools/proof-check.mjs target/basic.json
```

Replay binds certificates to source. The independent checker analyzes the supplied obligations. Check how many certificates were issued. Exporting with `--proof-emit-lean` leaves goals to prove.

For trusted source with a suitable model, run `node tools/proof-counterexample.mjs --source input.ts --fn increment --out target/incident.test.mjs` followed by `node --test target/incident.test.mjs`. Replay executes code. Report any failure to reproduce a partial model. For runtime checks see `--proof-emit-js` and `--proof-runtime-only` in `docs/PROOF.md`.

Report the result, preconditions, model, trusted dependencies, skipped functions and reproduction command. Distinguish static proof, a single execution and explicit graph exploration. Keep unknown results and budget exhaustion inconclusive.
