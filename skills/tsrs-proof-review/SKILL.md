---
name: tsrs-proof-review
description: Use when auditing tsrs proofs for weak guarantees, vacuous success, contradictory assumptions, transitive trust, misleading coverage, or regressions in public contracts. Use for evidence-based review of existing specifications and proof reports.
---

# Review proof credibility

Identify the claim under review, entry points, revision and intended input domain. Read the requirement independently of the contract. Preserve the reviewed sources and baseline during the audit. Use scratch copies for experiments. Run examples from the fork root or substitute the local fork binary and project paths.

## Collect comparable evidence

For a linked library use its public barrel as the first input. Include disconnected roots explicitly. For a single self-contained file replace the project arguments with its path.

```sh
target/debug/tsrs --proof --proof-project-root src --proof-discover src/index.ts --proof-quality --proof-coverage --proof-json
target/debug/tsrs --proof --proof-project-root src --proof-discover src/index.ts --proof-trusted-base
target/debug/tsrs --proof --proof-project-root src --proof-discover src/index.ts --proof-public --proof-reject-vacuous --proof-no-assumptions --proof-no-trusted
```

Keep the exit code, stderr and unfiltered JSON together. Policy failures can follow a complete report. Type errors can prevent JSON output. Reports may contain source-derived bodies and formulas. Keep them within the authorized workspace.

Use the last command as a probe for exceptions to a strict policy. Compare its findings with the project's actual policy. See `docs/proof/quality.md` under “Report reference” and “Project gates”.

## Trace the guarantee

1. **Scope.** Check `coverage.modules` against the intended entry points and dependencies. Identify unsupported, unverified, failed and trusted functions. Compare `coverage.coverage_percent` with `quality.strict_coverage_percent` and include the denominator. A verified function can lack an explicit meaningful guarantee.
2. **Feasibility.** Inspect `report.functions`, diagnostics and `quality.inconclusive`. Exhibit a valid input for each important case. Look for an impossible precondition, an assumption that contradicts a feasible path, or a return that can never occur. A function that always throws can satisfy incompatible normal postconditions. Review exceptional guarantees and progress separately.
3. **Trust.** Follow `quality.functions` through `conditional_on`, `axioms` and `local_assumptions` back to the declaration. Check `verified_without_assumptions`. The recheck removes all local assumptions together while retaining callee contracts. A failed recheck cannot identify one indispensable assumption. A null result means the recheck did not run. Record conditional callers across modules.
4. **Model.** Review `trusted_base` for arithmetic, Z3, external effects and scheduling. Test whether aliases, object identity, mutations before throws, NaN, signed zero or another callback order change the business outcome. Match each concern to the model actually selected.
5. **Strength.** Read `redundant_ensures` as one-based positions. Two duplicate clauses can each appear redundant in isolation. Keep at least one copy of each required guarantee. Look for missing outputs, effects and failure cases even when every existing clause is necessary.

## Challenge a passing proof

Configure Z3 using “Optional Z3 arithmetic” in `docs/PROOF.md`. Run the following on an isolated candidate or use the project arguments above when imports matter.

```sh
target/debug/tsrs --proof --proof-quality --proof-strength candidate.ts
```

For example, consider a reservation implementation returning the smaller of stock and demand. If the clauses only require a nonnegative result bounded by both inputs, `return 0` survives. With stock 1 and demand 2, the implementations return 1 and 0. Check whether the business rule requires maximal fulfillment before classifying this as a defect.

| Mutation outcome | Interpretation |
| --- | --- |
| Survived | A verified alternative differs observably on a solver witness. Report the witness and the missing requirement. |
| Equivalent | The comparison found equivalence in the selected model. |
| Rejected | A counterexample violates the replacement's contract. |
| Not proved or inconclusive | Inspect the failed proof or resource limit. Keep the finding unresolved. |

A finite campaign cannot establish completeness. For an existing API baseline, repeat the linked command with `--proof-api-check baseline.json` using the same verifier revision. Review strengthened input restrictions, lost guarantees, changed exceptional behavior and new axioms. The API check can reject a newly introduced assumption even if the body verifies without it. Examine new exports separately.

## Report actionable findings

Lead with the highest-impact finding. For each, include file and clause, affected callers, expected behavior, evidence or counterexample, and the smallest correction. Distinguish an implementation error, an underspecified contract, an accepted trust dependency and insufficient evidence. If no defect is established, state what was checked, which cases remain outside the model and which results were inconclusive.
