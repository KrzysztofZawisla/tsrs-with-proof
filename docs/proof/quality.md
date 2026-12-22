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

For functions with loops (including loops inside a branch), async functions, `@heap` and
`@collections`, `--proof-strength` also tries up to 12 edits to the TypeScript syntax tree.
It collects up to 512 sites and tries one of each kind first. Edits can omit effects, clear
a slot, replace a field assignment with a self-reference, invert `===` or `!==`, move a
comparison boundary, zero a literal or flip a Boolean inside a trap, task or reaction.
For example, the mutation `a.next = a` can expose a contract that checks the returned
root but says nothing about a cycle reachable from it.

The checker type-checks and lowers each edit independently, including linked sources in
project mode. It leaves source files untouched. A changed inferred collection contract
is inconclusive. An invalid or unsupported edit has its own verdict. A surviving mutation
must verify and have a distinguishing execution under the same observations as the
relational check below. A failed induction, an incomplete object correspondence or a
different queue topology alone cannot establish this. Inspect
`quality.functions[name].mutations` for individual verdicts and source locations.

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

### Checking refactors against Git

Run from the working tree with Z3 configured.

```sh
target/debug/tsrs --proof-refactor --base HEAD --proof-json
```

This resolves the revision to a commit and compares it with files on disk. The default
base is `HEAD`. The command includes tracked changes, staged changes still present in
the working tree and untracked non-ignored TypeScript files. It reads Git blobs without
checking out a revision. It never loads a program as executable JavaScript.

Each row in `checks` identifies the file and function. `different` reports a distinguishing
execution. `contract` means signature, export or guarantee compatibility failed.
`trust` indicates a new proof dependency. `added`, `removed` and `inconclusive` also
prevent a successful exit. The JSON includes the resolved `base` and a Boolean `passed`.
No changed inputs, a missing baseline, a renamed file, unsupported module imports or an
infeasible contract cannot silently pass. By default each changed file is a standalone unit.
This check concerns lowered functions. It does not certify module initialization,
file layout, declarations, or downstream callers.

To compare linked code, supply a project directory and entry file. The first command
checks the working tree against HEAD. The second compares two commits and ignores
uncommitted edits, including edits to the entry file.

```sh
target/debug/tsrs --proof-refactor --base HEAD --proof-project-root src src/index.ts --proof-json
target/debug/tsrs --proof-refactor --base HEAD^ --head HEAD --proof-project-root src src/index.ts --proof-json
```

In shells that interpret the caret, quote the revision or use a commit hash.
The JSON reports the resolved commit IDs in `base` and `head` (null for the working tree).
The linker discovers relative dependencies separately in each tree, including
re-exports. Supply additional files after the entry to include disconnected roots.
Only regular Git blobs are read for a revision. The check covers all functions in
the selected closures, even on an empty diff. Follow the project discovery limits
in [project verification](../PROOF.md#project-verification-and-proof-coverage).

Both trees must type-check and lower. The checker compares entry export bindings,
contracts and transitive proof dependencies. A verified caller with identical
lowered code and calls may receive `dependent`. This is a joint check with all
the callee rows. Never interpret that row alone as an equivalence verdict.
Changed call expressions can remain inconclusive. Added or removed functions,
including private helpers, prevent a passing result. Keep the public API check
for compatibility policy and review TypeScript declaration changes separately.

### Loop equivalence

The checker splits the lowered scalar control flow at every loop test. It pairs loop heads,
then compares the paths from entry and from an arbitrary common state at each paired head.
Both executions must return the same value or reach the same next head with matching
bindings under the same conditions. Local variables are paired by lexical position. A
labeled jump discards the scopes it exits and resumes at its target. The argument covers
arbitrarily many visits, including matching divergence. Termination is a separate property.

```ts
function f(x: boolean, y: boolean): boolean {
    outer: while (x) {
        while (y) {
            y = false;
            continue outer;
        }
        x = false;
    }
    return x || y;
}
```

Replace `y = false` by `y = !y`. The updates agree whenever that statement executes.
A nested loop can also return early, break to an outer loop or be followed by another loop.
The proof uses the lowered tests and assignments, without assuming user loop invariants.

When equal steps fail, the checker tries two or three tests on one side against one on
the other and also the ratios 2 to 3 and 3 to 2. Positive strides preserve progress on
both sides. Intermediate returns are retained. The checker can additionally try an
inverted Boolean or a negated number at one of the first four lexical slots on matched
entry heads, proving the relation initially and after each equal step. For example, a
loop storing `done` can match one storing `!done` if subsequent reads compensate.

When these arguments fail, the checker tries concrete entry paths after 1, 2, 5, 10 and 20
loop tests across all nesting levels. A negative result requires two reachable returns.
A positive bounded result requires a proof that neither side can continue. A reachable
frontier, unmatched divergence, unsupported control flow or an exhausted solver budget
can produce `null`. A single induction state that violates the relation never suffices
for a counterexample.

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

**Open graphs.** Both `@collections` executions start from shared input addresses, cells,
sizes, prototype links and insertion order. A symbolic address and key can distinguish
any two modeled stores without traversing or unfolding the input graph. This includes
cycles, shared children, holes, sizes, links and the relative order of live Map and Set
keys. Incoming cells, keys and prototype links cannot contain a newly allocated object
or Symbol. The comparison observes normal and exceptional exits and the whole modeled
heap, including local allocations. This can distinguish changes that a caller cannot see.

**Fresh identities.** The checker searches for a one-to-one correspondence within each
allocation kind. Variable names are search hints. The correspondence can depend on the input
and must agree across the returned root, every observed edge and every active event on that
execution. One input must defeat all candidates to establish a difference. For instance,
swap the two declarations in this example and rename both locals consistently. The cycle
still matches. Changing `b.next = a` to `b.next = b` breaks it even though the root stays
the same. Use `--proof-strength` to see whether the contract catches the edit.

```ts
interface Link { next: unknown; value: unknown }
// @collections
// @ensures result === result
export function graph(t: object, u: object): object {
    const a: Link = { next: null, value: t };
    const b: Link = { next: null, value: u };
    a.next = b;
    b.next = a;
    return a;
}
```

**Private graphs.** For synchronous `@heap` functions with scalar inputs and a scalar
result, the checker expands finite numeric and Boolean storage columns into separate
bindings. Reads select a cell by identity. Writes evaluate the receiver and value before
updating matching slots. Bounds are checked under the relevant branch and short-circuit
guards. Only the result can escape this private heap. See the [cyclic and conditional
examples](../../crates/tsrs_proof/tests/fixtures/heap.ts). This path accepts nonempty
top-level columns of at most 256 slots each. A failed bounds check or an allocation that
grows storage during execution can leave the result unresolved.

**Live Proxy handlers.** The checker compares trap invocations in execution order,
including guarded events, arguments, outcomes and heap effects. It observes targets,
handler references, revocation state, accessor and method identities, descriptor flags,
prototype links, fresh Symbol descriptions and captured values. Two closures sharing
a mutable location must still share it on the other side. Replacing a trap while a Proxy
is live can change later observations. Even a dormant getter can expose a change to the
captured state in this model.

A model may show `heap.address`, `heap.key`, before/after cells and `difference.exit`,
`difference.event` or `difference.layout` for the first candidate correspondence.
Identical return values or selected cells can accompany a layout difference. Model
projection is best effort. A solver may decide satisfiability without returning the values.

**Limits.** Different allocation counts or kinds, incompatible entry constraints,
unresolved captures, opaque effects and recursive summaries can give `null`. Different
handler code can expose an execution difference. Otherwise a matching executable layout
is required for a proof. For plain unordered graphs with at least four interchangeable allocations, a quantified
query can prove the existence of an input-dependent bijection before further enumeration.
A failed quantified attempt falls back to checked candidates. For closed dynamic
`@heap` programs using `@nonlinear`, identical lowered allocation operations and
contracts can match by pairing successive appends after verification. Differently shaped
dynamic allocation loops remain unresolved.
The fallback search can be factorial in the number of interchangeable
allocations. The product limits each side to 128 exits and 4,096 event observations,
guard-dependent matching to 16,384 event pairs and the SMT query to 4,000,000 bytes.
An incomplete search can prove equivalence when its candidates already cover the domain.
It cannot establish that no correspondence exists.

### Promise interleavings

For closed scalar async code the existing frontend expands supported Promise reactions in
microtask order. Comparison checks matching counts of simple lowered suspension markers and
settled scalar results. For an explicit `@schedule` with `drain()`, one symbolic rank per task
is shared between versions. Source FIFO, parent registration and microtask priority restrict
both executions. Every aligned dispatch compares the resulting heap and, for `@total`, the
first settlement. A failure can show `job[0].turn` and `job[1].turn` in its model. Swapping
independent schedules on just one side cannot create a witness.

A recurring handler may enqueue a finite tree of microtasks. Each dispatch includes its
entire FIFO microtask checkpoint, including jobs enqueued by other microtasks. Recurring
handlers cannot post new task sources. Closed scalar `race` and `any` inputs can include
nested races and first-fulfillment combinators. All array initializers run before
reactions are attached. A pending winner or aggregate rejection can still be unsupported.

For a recurring `@schedule`, both versions must use the same set of source names. The
registration order of distinct recurring sources can change. The checker relates the
initial states, then checks each possible source from an arbitrary related state that
satisfies the independently checked invariants. Each step must preserve the relation on
the heap and captured cells, or deliver matching exceptions or settlements. There is no
fixed event count in this induction and no assumption that a particular source gets a turn.

- `run()` requires `@invariant`. The queue may stop at any point, including before the
  first event. The checker compares the continuation on every possible stop.
- `@total` with `untilSettled()` requires `@decreases`. Each implementation must prove
  progress while pending. The comparison checks the first fulfillment or rejection
  and the heap at each dispatch, including the winning turn.

If induction fails, the checker separately looks for reachable differences from the
actual entry through up to five dispatches. For `run()` it also checks stopping before
each of these dispatches. A projected witness can include `event[0].source`,
`event[1].source`, `before.throw`, `after.throw`, return or thrown values and selected
cells. An undefined final source indicates a stop. If model conversion fails, the checker
can recover the event sequence by rechecking each choice with all prior choices fixed.
Agreement on those prefixes alone leaves the result unresolved.

See [finite queues and recurring callbacks](../../crates/tsrs_proof/tests/fixtures/schedules.ts)
and [settlement examples](../../crates/tsrs_proof/tests/fixtures/progress.ts). Extract one
matching function and the interface declarations when exploring a particular race. The
explicit queue supports one scheduling phase per function. Mixing posted and recurring
jobs, changing the source set, carrying dynamic handler layouts through recurring
boundaries, arbitrary host thenables and general host scheduling remain outside this
comparison. No implementation is run by the comparison command.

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
It probes up to twelve constants and four numeric parameters. For nested and sequential loops without
explicit invariants it eliminates failed candidates together and verifies the survivors
from entry. It also checks proposed ranks at individual loop sites. For direct recursion
with a supplied decreasing measure, the candidate replaces the recursive hypothesis
and the program is checked again. In the kernel, Boolean candidates include negated
parameter values. With a supplied postcondition the analyzer can try deleting preconditions
one at a time and report a sufficient subset. This is a greedy reduction with no
minimality guarantee. Collection inference can propose `@modifies` for direct field
assignments and simple Map or Set updates on parameters. The frame checker validates them.

Inference is advisory. It never rewrites sources or upgrades the original verdict.
A missing candidate gives no evidence that a property is impossible. General mutual
recursion, indirect effects and arbitrary graph invariants remain open.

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
