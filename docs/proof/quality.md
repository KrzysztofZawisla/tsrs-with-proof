# Proof Quality for library authors

Start with the [local build](../../README.md#build-and-run). Run these commands from the repository root.
Use the binary from this fork throughout. The public npm package belongs to upstream.

## Project gates

Create `target/demo/lib.ts` with this helper.

```ts
// @ensures result >= 0
export function magnitude(x: number): number {
    // @assume x >= 0
    return x;
}
```

In `target/demo/index.ts`, export a function that relies on it.

```ts
import { magnitude } from "./lib";

// @ensures result >= 0
export function distance(x: number): number {
    return magnitude(x);
}
```

```sh
target/debug/tsrs --proof --proof-project-root target/demo --proof-discover target/demo/index.ts --proof-quality --proof-coverage
target/debug/tsrs --proof --proof-project-root target/demo --proof-discover target/demo/index.ts --proof-strict-coverage --proof-min-coverage 100
```

Both contracts verify in the kernel model. Ordinary coverage reaches 100%. The second command fails
with 0% independent coverage. Replace the assumption and return with
`if (x < 0) { return -x; } return x;` and rerun. Both proofs are now independent.
This example uses the default mathematical number model. Use [binary64](../PROOF.md#optional-z3-arithmetic)
when NaN, infinities, rounding or signed zero matter.

The compiler checks TypeScript before lowering. Project linking resolves relative imports and re-exports
to canonical functions. Verification generates path obligations, checks kernel terms or runs the selected
external solver, validates eligible core translations and propagates failed dependencies. Quality analysis
walks the linked call graph to a fixed point, including cycles. It runs after cache lookup.
API policy checks the entry module's exports. Coverage includes private dependencies too.

| Flag | Decision |
| --- | --- |
| `--proof-quality` | Print independent, conditional and inconclusive counts, provenance and redundant kernel postconditions. Each redundancy check uses all other postconditions. Two duplicates can each be redundant. Keep one. |
| `--proof-no-assumptions` | Fail on any lowered `@assume`, even one unnecessary for verification. |
| `--proof-no-trusted` | Fail on any loaded `@trusted` declaration, including private helpers. |
| `--proof-reject-vacuous` | Reject detected contradictions, inconclusive dependencies, unknown entry feasibility and reported unreachable or unknown assertion paths. |
| `--proof-strict-coverage` | Use independent contracted functions as numerator for text and the minimum gate. Combine with `--proof-min-coverage N` to enforce a threshold. |
| `--proof-public` | Require an explicit verified guarantee and feasible evidence for every public function. Combine with the trust gates to forbid conditional exports. |

When an assumption makes a previously feasible path provably contradictory, gradual mode warns and
strict mode fails. The kernel checks the path before and after the assumption. A previously impossible
branch does not establish a new contradiction. The test is incomplete when the kernel cannot establish
inconsistency. Contradictory normal postconditions alone can describe an always-throwing function.

For a verified function the analyzer removes **all** local assumptions and runs the verifier again
with the same callee contracts. A successful recheck discharges the group. Failure conservatively
retains every member. This does not isolate a minimum set. Trusted callees and undischarged groups
propagate even through calls in branches that may never run. Independence refers to these two
explicit sources of trust. It still relies on the frontend, arithmetic model, specified input
domain, external environment assumptions and any Z3 verdict. Review `--proof-trusted-base` too.

## API review

After fixing the example, save a reviewed baseline once. Use a fresh filename.

```sh
target/debug/tsrs --proof --proof-project-root target/demo --proof-discover target/demo/index.ts --proof-api-save target/v1.json
target/debug/tsrs --proof --proof-project-root target/demo --proof-discover target/demo/index.ts --proof-api-check target/v1.json
```

Version 2 has a top-level `version` and an `exports` object keyed by public name. Each entry holds
`signature`, `arithmetic`, `requires`, `ensures`, `signals`, `total`, `no_throw`, `never_panics`,
`collection` and `axioms`. Formula fields use serialized verification IR. Version 1 snapshots
without axioms are read as having none. Regenerate only after review. Protect the reference file
from changes in the candidate build.

| Change to the library | Result for an existing export |
| --- | --- |
| Weaker precondition, stronger postcondition | Accepted when the checked implications succeed. Non-kernel modes require clause retention. |
| Removed export, changed lowered signature or arithmetic, lost safety or termination flag | Fails |
| Changed exceptional or collection clauses | Requires review |
| New local or transitive assumption, new trusted callee or changed trusted contract | Fails, even if an assumption can be discharged |
| Added export | Allowed if it passes the public gate. Use the trust gates to review new exports too. |

Assumption labels include occurrence order and a digest of the substituted path formulas.
Changing their order or context can require review. Trusted declarations use a semantic digest
without the implementation body. These are comparison keys, not signatures of authenticity.
Keep the verifier revision fixed for a comparison. Check TypeScript declarations separately.

## Contract Strength

Save the following in `target/weak.ts` and [configure Z3](../PROOF.md#optional-z3-arithmetic).

```ts
// @ensures result >= 0
export function abs(x: number): number { return 0; }
```

```sh
target/debug/tsrs --proof --proof-strength --proof-quality target/weak.ts
```

`return 1` survives. It satisfies the contract and differs observably from the implementation.
`return 0` is equivalent. Strength probes replace the whole body with constants, same-type arguments
and numeric negations and squares, taking up to four matching parameters. A survivor needs both a
verified replacement and a solver witness distinguishing the results on the specified domain.
Kernel numeric comparisons use real polynomial SMT, IEEE comparisons use binary64.
`rejected` indicates an SMT counterexample to the mutant's contract. `not proved` includes kernel
proof failures. `inconclusive` includes solver limits. These findings are advisory. A finite set of
mutations cannot establish completeness. The verifier never executes these replacement bodies.

For a function with a top-level loop, an async function or an explicit collection contract,
`--proof-strength` also probes up to eight edits from the TypeScript syntax tree. These include
omitting an effect, clearing a slot, changing a comparison boundary, zeroing a literal or flipping
a Boolean inside a trap, task or reaction. Each candidate goes through type checking and lowering
again, including linked sources in project mode. Source files remain untouched. The mutation must
verify before the relational checker looks for a difference. A changed inferred collection
contract is inconclusive. An invalid mutant is reported separately. Read
`quality.functions[name].mutations` for the individual verdicts and source locations.

## Equivalence checking

Save `export function f(x: number): number { return x; }` in `target/before.ts`.
Copy it to `target/after.ts` and change the return expression to `x + 0`.

```sh
target/debug/tsrs --proof --proof-equivalent target/before.ts target/after.ts --proof-json
```

Z3 can choose `-0`, producing `-0` before and `+0` after. The query shares symbolic inputs,
executes both bodies with separate bindings and compares their guarded exits using SameValue.
NaNs compare equal. This command always uses binary64 for numbers, including unannotated code.
It checks matching function names, export flags, parameter names and types, return types and
identical lowered preconditions. For scalars the result comparison is independent of declared
postconditions. For collections the checker retains execution, frame, callee and trap obligations. It compares
normal and exceptional exits independently of the two outer postconditions. Run ordinary proof
verification separately to check each declared contract.
Run with two standalone files. The standalone JSON contains `equivalent` (true, false for a
counterexample, null for unresolved), `functions` on success and `error` on failure.
Only proven equivalence exits zero. A model difference is evidence about the specified observations.
Check it against the JavaScript host before treating it as an executable defect.

### Loop equivalence

Compare `function f(x: boolean): boolean { while (x) { x = false; } return x; }` against
the same function using `x = !x;`. The update expressions differ outside the loop, but both
produce false under its guard. The checker establishes equal initial bindings and starts
both loop bodies at one arbitrary shared head. It compares all possible transitions.
Two returns must agree, two back edges must restore equality, and a return paired with
another iteration fails the lockstep argument. Breaks execute the suffix and continues
return to the head. This argument covers arbitrarily many iterations and permits matching
divergence. It does not certify termination.

The induction pass handles one top-level scalar loop, a straight-line prefix, branches in
the body and a pure suffix. It uses no user invariant as a premise. If induction is inconclusive,
the checker tries 1, 2 and 5 loop-head visits from the actual entry. A difference requires two
reachable exits. Bounded agreement is sufficient only when the solver also proves that neither
side can continue. Remaining paths, unsupported jumps, nested loops or solver limits can yield null.

### Heap identity and Proxy

Save the following as `target/store.ts`. Change `a.value = b` to `a.value = a` in a copy named
`target/self.ts`.

```ts
// @collections
// @ensures result === a
export function store(a: { value: unknown }, b: object): object {
    a.value = b;
    return a;
}
```

```sh
target/debug/tsrs --proof --proof-equivalent target/store.ts target/self.ts --proof-json
target/debug/tsrs --proof --proof-strength target/store.ts
```

Both versions return the same reference. A distinguishing input has distinct identities for
`a` and `b`. Try adding `// @requires a === b` to both functions. This removes that witness.
Two separately serialized object trees would lose this distinction.

The product shares input addresses, the initial heap, prototype links and insertion order.
It compares normal and exceptional exits and all modeled cells using an arbitrary address and
key, including holes, sizes, links and the relative order of live Map and Set keys. Incoming
aliases and cycles remain possible. A witness can include `heap.address`, `heap.key` and selected
before/after cells. Those selectors need not differ if the witness concerns a different observation.
The comparison covers the modeled heap including local allocations. This can distinguish internal
state invisible to a caller. It does not search for an arbitrary renaming of fresh objects.

Proxy observations include actual trap calls, arguments, normal trap results and heap effects.
Revocation uses the same modeled storage as ordinary verification. Descriptor layouts, handler
code, captures and allocation constraints must align for a positive result. Changes to trap
code can still yield a concrete counterexample. Otherwise unmatched executable layouts,
unpaired event guards, abstract external choices, recursive summaries and divergent allocation
prefixes are inconclusive. The checker limits each side to 64 exits and 512 event observations.

### Promise interleavings

For closed scalar async code the existing frontend expands supported Promise reactions in
microtask order. Comparison checks matching counts of simple lowered suspension markers and
settled scalar results. For an explicit `@schedule` with `drain()`, one symbolic rank per task
is shared between versions. Source FIFO, parent registration and microtask priority restrict
both executions. Every aligned dispatch compares the resulting heap and, for `@total`, the
first settlement. A failure can show `job[0].turn` and `job[1].turn` in its model. Swapping
independent schedules on just one side cannot create a witness.

See [finite task queues](../../crates/tsrs_proof/tests/fixtures/schedules.ts) and
[settlement examples](../../crates/tsrs_proof/tests/fixtures/progress.ts). Extract a single
matching pair and the interface declarations when exploring a particular race. Different task
topologies, recurring sources, arbitrary host thenables and unbounded asynchronous contexts
are outside this relational check. Normal verification can still check individual contracts
for some of these cases. No implementation is run by the comparison command.

## Advanced inference

```ts
function shift(x: number): number { return x + 7; }
// @requires x >= 0
function down(x: number): number {
    let i = x;
    while (i > 0) { i = i - 1; }
    return i;
}
```

Save as `target/infer.ts` and run `target/debug/tsrs --proof --proof-infer target/infer.ts`.
Use gradual mode to explore unannotated functions. Look for an output relation involving
`old(x) + 7`, the invariant `i <= x` and the checked rank `i - 0 + 1`. The extra unit allows a fractional last step below zero. Copy useful clauses into the
source, remove diagnostic line suffixes and rerun strict mode.

The kernel projects loop-free paths, mines constants and proposes bounds and offsets.
It probes up to twelve constants and four numeric parameters. For a single top-level loop with
a simple body and no explicit invariants, Houdini elimination drops candidates failing initiation
or preservation and repeats until the remaining group checks. A comparison guard can suggest a
difference as a decreasing measure. Only checked groups support subsequent postconditions.
This is advisory and does not change the original verdict, coverage, API or source. Calls,
general recursion and heap synthesis are outside this kernel pass. The report also collects
existing checked SMT and [collection inference](../PROOF.md) results. Empty suggestions mean no
candidate was reported. They do not prove that no useful invariant exists.

## Report reference

Use one active file or one linked project per JSON artifact. Always inspect the exit code.
Compiler errors may prevent JSON output. Policy failures go to stderr after rendering.

| Normal JSON field | Meaning |
| --- | --- |
| `schema_version` | 2 for the normal proof report. Separate from API and certificate formats. |
| `report.functions`, `report.core` | Status, obligations, source spans, warnings, errors and local axioms, plus core translation results. |
| `diagnostics`, `trusted_base`, `filter` | Diagnostics, model assumptions and optional display filter. Filtering does not narrow gates, quality or coverage. |
| `failed_contracts` | Failed function IR keyed by linked name. Collection entries expose `clauses` and `sources` instead of a body. Treat reports as potentially sensitive. |
| `coverage.functions`, `verified`, `failed`, `unverified`, `unsupported`, `trusted` | All loaded functions and their status counts. |
| `coverage.contracted_verified`, `coverage_percent`, `modules` | Feasible verified functions with an explicit meaningful guarantee, floor of 100 times that fraction, and per-module totals. Empty denominator gives null. Ordinary coverage includes conditional proofs. |
| `coverage.inconclusive_entries`, `obligations`, `proved` | Entries with feasibility warnings including inherited ones, generated obligations and successful obligations. One SMT group may cover several assertions. |
| `coverage.kernel_verified`, `total_verified`, `core_validated` | Verified kernel functions, verified functions carrying the total flag and count of core reports. None counts issued certificates. |
| `quality.independent`, `conditional`, `inconclusive` | Verified feasible functions split by explicit dependency, plus a separate count of flagged feasibility or reachability issues. |
| `quality.independent_contracted`, `strict_coverage_percent` | Independent contracted count and percentage over all functions. Read these fields even when strict coverage is selected. |
| `quality.assumptions`, `trusted`, `functions` | Local occurrence totals and per-function evidence. Each entry exposes `axioms`, `conditional_on`, `local_assumptions`, `verified_without_assumptions` (null when untested), `redundant_ensures` (one-based), `mutations` and `inferred`. Request optional analyses to populate them. |

## CI examples

These examples assume a library at `src/index.ts` and a reviewed baseline in `ci/api.json`.
For solver-backed projects configure Z3 on the runner before checking. Cache only the proof cache,
keyed by verifier revision. Keep reports as separate build artifacts.

### GitHub Actions

```yaml
name: Contracts
on: [push, pull_request]
jobs:
  verify:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v4
      - run: cargo build --locked -p tsrs_cli
      - run: |
          target/debug/tsrs --proof --proof-mode strict --proof-project-root src --proof-discover src/index.ts \
            --proof-cache-dir target/proofs --proof-jobs 2 --proof-timeout-ms 12000 --proof-memory-mb 512 \
            --proof-api-check ci/api.json --proof-reject-vacuous --proof-strict-coverage --proof-min-coverage 90 \
            --proof-quality --proof-json > target/proof.json
      - uses: actions/upload-artifact@v4
        if: always()
        with:
          name: proof-report
          path: target/proof.json
```

### GitLab CI

```yaml
contracts:
  image: rust:1.100.1
  script:
    - cargo build --locked -p tsrs_cli
    - >-
      target/debug/tsrs --proof --proof-mode strict --proof-project-root src --proof-discover src/index.ts
      --proof-api-check ci/api.json --proof-no-assumptions --proof-no-trusted --proof-reject-vacuous
      --proof-quality --proof-json > target/proof.json
  artifacts:
    when: always
    paths: [target/proof.json]
```

## Troubleshooting and independent evidence

- **Cache miss after editing a helper.** Keys include mode, normalized lowered function and reachable
  callees. Comments and coordinates usually survive relocation. Changed contracts, implementations,
  bindings or cache schema invalidate entries. Use `--proof-clean-cache` with `--proof-cache-dir`
  for a cold run. Type checking and lowering still run. SMT results are recomputed.
- **Timeout or unknown.** Check the absolute `TSRS_PROOF_Z3` path. Reduce `--proof-jobs` before
  increasing per-process limits. The internal SMT timeout can be shorter than the wall budget.
  Node and WASM overhead are outside the solver allocation limit. Model extraction is a separate run.
- **Failed proof without a runnable test.** Follow [counterexample replay](../PROOF.md#executable-counterexamples).
  Pass `--bin target/debug/tsrs.exe` on Windows if needed. The generator executes your source.
  A partial model, unsupported input graph or unstable outcome can prevent reproduction.
- **Certificate review.** The flat JSON `functions` array stores function IR, mode, obligation
  contexts, goals and terms, trusted IR, recursive dependencies and shared dependency names.
  Count entries to measure actual issuance. [Independent checking](../PROOF.md#independent-checks-and-mutation-campaigns)
  validates supplied sequents. CLI replay additionally binds them to regenerated source obligations.
  The Lean laws cover selected mathematical models only. Exported Lean goals still require proofs.
