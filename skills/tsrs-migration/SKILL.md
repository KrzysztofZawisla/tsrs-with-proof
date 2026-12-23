---
name: tsrs-migration
description: Use when introducing tsrs-with-proof to an existing TypeScript application, library, or monorepo. Inventory verification boundaries, select a pilot, add contracts incrementally, baseline coverage, and roll out stricter CI checks.
---

# Migrate a TypeScript project gradually

Preserve the existing build, tests, module resolution and public behavior while adding verification. Establish the project's current commands, package manager, workspace boundaries, exported entry points and CI requirements. For a planning request, provide the staged plan and evidence available without changing the project.

## Establish a baseline

Use a binary built from this fork or installed from the team's private registry. The public npm package can have the same version. Record the fork revision, binary path, solver configuration and project commit. The examples below use `tsrs` for this executable from the consumer's working directory.

1. Run the existing type check and tests. Record pre-existing failures. For a conventional single project compare `tsrs -p ./tsconfig.json --noEmit` with its regular type check. Keep project-reference builds and framework-specific checks intact.
2. Select a small, meaningful unit with a clear rule, an existing test and few dependencies. Prefer a deterministic calculation or state transition called by real consumers. Identify one valid result and one forbidden behavior.
3. Map each entry to reachable relative imports and external boundaries. Discovery does not expand tsconfig globs, path aliases or npm packages. It rejects imports outside the canonical root. List disconnected roots explicitly. The first file determines public exports.
4. Choose a root that encloses the pilot's local dependencies. Keep a separate inventory of excluded packages and functions. If the full entry cannot lower, start with a self-contained leaf. Gradual mode still type-checks and lowers its inputs.

For a single file and a linked pilot respectively, adapt these examples to the selected scope.

```sh
tsrs --proof --proof-mode gradual --proof-quality --proof-coverage src/domain/reserve.ts
tsrs --proof --proof-mode gradual --proof-project-root src --proof-discover src/domain/index.ts --proof-quality --proof-coverage --proof-json
```

Keep one unfiltered UTF-8 report per scope with the command, exit code and stderr. Read `coverage.modules`, `coverage.functions`, `coverage.contracted_verified` and `quality.strict_coverage_percent`. Record unverified, unsupported, conditional, inconclusive and failed cases separately. A type or lowering error may leave no report.

To demonstrate the difference between acceptance and coverage, run these from the fork root.

```sh
target/debug/tsrs --proof --proof-mode gradual --proof-quality --proof-coverage crates/tsrs_proof/tests/fixtures/strict.ts
target/debug/tsrs --proof --proof-mode strict crates/tsrs_proof/tests/fixtures/strict.ts
```

The gradual run accepts the fixture with one verified and one unverified function. Neither carries an explicit meaningful guarantee, so coverage is 0%. Strict mode rejects the unannotated function.

## Migrate a vertical slice

- Start at a leaf and move toward its exported caller. Ask what the caller needs to rely on. Use `--proof-infer` to collect candidates, then compare them with acceptance tests and write an explicit `@ensures`. Keep validation obligations on the correct side of the API.
- For a failure, separate TypeScript errors, unsupported lowering, violated obligations and solver limits. Preserve a minimal failing example. If a refactor is needed, keep it separate from annotations and compare observable results, exceptions, mutations and object identity.
- For external code, document the boundary, assumed guarantee, consumer, justification and removal condition. Use an explicit trusted contract only when the project authorizes that dependency. Track inherited trust in callers. Keep unsupported framework glue covered by its existing tests.
- Run the pilot again after each step. Check that callers can establish preconditions and that the same negative example still fails for the intended reason. Run the consumer's ordinary tests and build. Inspect declarations or published artifacts if comments or compiler settings affect them.

## Verify selected properties in a mixed workspace

For projects using a local package with `tsrs/proof`, read [the workspace guide](../../docs/proof/workspace.md). The optional TypeScript 6 peer resolves symbols in the selected file set. Keep globs, classification, sample boundaries and reviewed rules in the consumer. Reuse the published library for projection, proof checking and reporting. Treat `analyzeProofWorkspace` and `proposeProofContracts` as discovery only.

Use `checkProofs` in verification mode for CI. Keep initialization and candidate output separate from accepted baselines. Compare exact policy signatures, caller fingerprints and lexical function identities when migrating older runners. Report scalar body proofs, local transfers and sampled runtime comparisons separately. Only enable replay on trusted code.

## Raise enforcement in stages

Use the same project arguments at each step. Select enforcement according to the agreed policy and measured baseline.

| Stage | Change | Evidence required to advance |
| --- | --- | --- |
| Observe | Add a separate report job with `--proof-mode gradual --proof-quality --proof-coverage`. | The job covers the intended modules, records failures and reports a stable denominator. |
| Protect progress | Add `--proof-strict-coverage --proof-min-coverage N` with the reviewed integer floor in place of `N`. | Check the independent count and the list of functions as well as the percentage. Removing a module can otherwise improve the percentage. |
| Protect exports | Use `--proof-public`. Save `--proof-api-save baseline.json` once on a reviewed revision. Run `--proof-api-check baseline.json` on changes. | Preserve the baseline outside the candidate build. Review new axioms, removed exports and changed domains. |
| Enforce the pilot | Use `--proof-mode strict --proof-reject-vacuous`. Add `--proof-no-trusted --proof-no-assumptions` if policy requires them. | All selected functions meet the policy. Strict mode alone can admit trusted functions. |

For larger scopes consider `--proof-cache-dir` and `--proof-jobs`. Keep separate resource budgets for solver calls. See `docs/PROOF.md` under “Project verification and proof coverage” and `docs/proof/quality.md` for CI examples, API compatibility and report fields.

Roll out one additional entry point at a time. Compare like-for-like counts before expanding scope. If a new gate disrupts the build, isolate the failed stage and retain its report. Restore the last accepted enforcement level only with project approval. Preserve earlier contracts and the reviewed API snapshot.

Report the pilot boundaries, before/after counts, remaining trust, unresolved failures, existing build status and next candidate module. State which enforcement changes were actually applied.
