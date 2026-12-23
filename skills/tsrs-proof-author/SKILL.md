---
name: tsrs-proof-author
description: Use when translating business rules, acceptance criteria, or API requirements into tsrs proof contracts, loop invariants, effect specifications, and termination measures. Use for designing or strengthening a specification.
---

# Author contracts from requirements

Start from the behavior a caller can rely on. Read the acceptance criteria, exported types, call sites and existing tests before deriving a formula from the implementation. If two interpretations produce different results, give the smallest distinguishing input and identify which requirement would resolve it.

Run examples from the fork root with `target/debug/tsrs` or substitute the consumer's local build of this fork. See `docs/PROOF.md` under “Annotations” and “Supported subset” for the exact syntax and model restrictions.

## Turn the rule into obligations

For each rule write down the accepted input domain, observable outcome, forbidden outcome and an example at the boundary. Map each part to a clause.

| Question | Specification decision |
| --- | --- |
| Who validates input? | Use `@requires` only for facts callers must already establish. Specify rejection behavior for invalid inputs the function is required to handle. |
| What must be returned? | Use `@ensures` with `result` and `old(...)` for entry values. Cover equality boundaries, empty inputs and tie breaking. |
| What can change? | Define the read and write footprint with `@reads` and `@modifies`. Use `@preserves` for protected state. Test shared references and distinct objects with equal fields. |
| What happens on failure? | Use `@signals` over `exception` and the visible state after failure. Use `@no_throw` when the contract forbids exceptions. Check normal and exceptional exits separately. |
| What progress is required? | Request `@total` where applicable. Supply inductive facts and a decreasing measure. State the scheduling assumptions for asynchronous results. |

## Worked example

A reservation must supply as much of a request as available stock permits. For nonnegative quantities, bounds alone permit a service that always supplies zero. The final disjunction forces one of the bounds to be attained.

```ts
// @requires stock >= 0
// @requires requested >= 0
// @ensures result >= 0
// @ensures result <= stock
// @ensures result <= requested
// @ensures result == stock || result == requested
// @total
export function reserve(stock: number, requested: number): number {
  if (requested <= stock) return requested;
  return stock;
}
```

Save the example in a fresh `reserve.ts` for a standalone check. For existing code keep the implementation intact while checking the proposed specification.

```sh
target/debug/tsrs --proof --proof-mode strict --proof-list-obligations reserve.ts
target/debug/tsrs --proof --proof-quality --proof-reject-vacuous reserve.ts
```

Check zero stock, zero demand, equal quantities and both orderings. With `stock = 1` and `requested = 2` the required result is 1. In a scratch copy replace the whole body with `return 0;` and confirm that the disjunction fails. Check the failed clause directly since a parse error would also cause a nonzero exit.

This example models nonnegative mathematical quantities. It does not enforce whole units or specify signed zero. If these matter, establish the exact data domain and use the supported model for it. Consult “Optional Z3 arithmetic” for `@ieee754` and `@nonlinear`.

## Derive invariants from the exit condition

1. Identify what the loop has already processed and which input or entry value describes it. Relate the accumulator to that prefix. Record untouched state and alias relationships.
2. Prove initialization, including a zero-iteration execution. Use the invariant and guard to justify the next read, then re-establish the invariant after every update and `continue`. Check each `break` and early return separately.
3. Combine the invariant with the false guard to derive the postcondition. If the postcondition does not follow, look for a missing relation between the processed prefix and the result.
4. Prove a nonnegative `@decreases` measure drops on each back edge or recursive call. In `crates/tsrs_proof/tests/fixtures/basic.ts` the function `sum` uses `n - i` under `i + 1 <= n`. Its nonnegativity guarantee alone cannot establish the exact sum. For mutable collections consider whether a callback can grow the remaining work.

For a concrete alias and frame example read `crates/tsrs_proof/tests/fixtures/proof-quality.ts`. For recursive effects read `inductive-effects.ts` in that directory. If inference helps, run `--proof-infer` and compare each suggestion against the original rule. A property inferred from a bug can still verify.

Deliver a mapping from each requirement to its clause, evidence and uncovered cases. Call out extra preconditions or changes to public behavior. Keep assumptions explicit and leave unsupported requirements open for review.
