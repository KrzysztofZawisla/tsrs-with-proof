# tsrs-with-proof

**What if the compiler could check that both increments survive an `await`?**

Write the behavior you expect in a TypeScript comment. Run `tsrs --proof`. For supported code,
the verifier checks the claim across the inputs and execution paths in its model. You can inspect
the obligations, see which assumptions the proof depends on and, in solver-backed modes, get
a concrete example of how a claim can fail.

[Build from source](#build-and-run) · [Try a contract](#try-a-contract) · [Explore the examples](#what-can-you-prove) · [Proof guide](docs/PROOF.md) · [Known limits](#what-verified-means)

This is an independent fork of [oxc-project/tsrs](https://github.com/oxc-project/tsrs), the Rust port
of the TypeScript 7 compiler and language server. It adds **experimental verification** to the CLI
and proof diagnostics to the editor. The ordinary type checker remains available without proof mode.

> **Source distribution only.** The public npm package `tsrs` belongs to upstream. Build this fork
> locally or [share your own build through Verdaccio](npm/README.md#local-registry-with-verdaccio).

## Two increments. One lost update.

Both callbacks read a number, wait, then write back the number plus one. The signature
`Promise<number>` fits every line. The first comment asks a more specific question.

Save this as `race.ts` in the repository root.

```ts
// @ensures result == 2
export async function incrementTwice(): Promise<number> {
  let count = 0;
  let left = 0;
  let right = 0;

  Promise.resolve(0).then(async () => {
    left = count;
    await 0;
    count = left + 1;
  });
  Promise.resolve(0).then(async () => {
    right = count;
    await 0;
    count = right + 1;
  });

  await 0;
  await 0;
  return count;
}
```

With the [local build](#build-and-run), try both checks. This example uses the built-in verifier
and needs no external solver.

```sh
./target/debug/tsrs --noEmit --target esnext race.ts
./target/debug/tsrs --proof --proof-mode strict race.ts
```

The type check passes. The proof command exits with an error and points back to the contract.

```text
incrementTwice: Failed
  ensures [FAILED] line 20:3: false; clause at line 1:4
```

**The result is 1.** Follow the two callbacks through the microtask queue.

| Step | Left callback | Right callback | Shared `count` |
| --- | --- | --- | ---: |
| 1 | Reads 0 and suspends | | 0 |
| 2 | | Reads 0 and suspends | 0 |
| 3 | Writes `0 + 1` | | 1 |
| 4 | | Writes `0 + 1` | 1 |

Move the read next to the write. Replace the body of **each** callback with these two lines
and remove the unused `left` and `right` declarations.

```ts
await 0;
count = count + 1;
```

Run the proof command again with the same contract.

```text
incrementTwice: Verified
  ensures [ok] line 16:3: true; clause at line 1:4
```

The second callback now reads the first callback's update. This example checks a specific local
FIFO queue. For a different question, jump to [what happens when the scheduler gets to choose](#when-the-scheduler-gets-to-choose).

## Build and run

Install Git and [rustup](https://rustup.rs/). The checkout pins the Rust toolchain.
Run these commands from a terminal with a native linker available.

```sh
git clone https://github.com/KrzysztofZawisla/tsrs-with-proof.git
cd tsrs-with-proof
cargo build --profile dev -p tsrs_cli -p tsrs_testrunner
./target/debug/tsrs --version
./target/debug/tsrs --proof crates/tsrs_proof/tests/fixtures/async.ts
```

On Windows the executable is `target\debug\tsrs.exe`. The default binary embeds the TypeScript
libraries. You can run the compiler and built-in proof checks without Node.js or a registry.
To type-check an existing project from this checkout, run
`./target/debug/tsrs -p path/to/project --noEmit`.

For a team build, follow the [private packaging guide](npm/README.md). The fork retains upstream's
package names. Use a dedicated registry with public fallback disabled for `tsrs` and `@tsrs/*`.
Record the source commit with each build because the version alone cannot identify the fork.

## Try a contract

Save this as `increment.ts`. Unlike the closed example above, this function has an input.
One contract describes a whole family of calls.

```ts
// @requires x >= 0
// @ensures result == old(x) + 1
// @total
export async function increment(x: number): Promise<number> {
  return (await x) + 1;
}
```

| Clause | What it asks the verifier to do |
| --- | --- |
| `@requires x >= 0` | Assume the input is nonnegative when checking the body. Check this premise at verified call sites. |
| `@ensures result == old(x) + 1` | Prove that the resolved value equals the entry value of `x` plus one in the selected arithmetic model. |
| `@total` | Request termination and safety checks supported by this model. |

```sh
./target/debug/tsrs --proof --proof-mode strict increment.ts
./target/debug/tsrs --proof --proof-list-obligations increment.ts
./target/debug/tsrs --proof --proof-trusted-base increment.ts
```

Change `+ 1` in the body to `+ 2` and rerun the first command. The function still returns a
number, but its implementation has drifted from the contract. Revert that change before continuing.

**The arithmetic model matters.** In JavaScript, adding one to `2 ** 53` yields the same number.
The default arithmetic model abstracts away that rounding. Use
[`@ieee754`](docs/PROOF.md#optional-z3-arithmetic) when a claim depends on binary64 behavior,
including signed zero, infinities or NaN.

## What can you prove?

Start with the question a reviewer would ask about a change. Each link opens executable TypeScript
from the integration suite.

| Review question | What the verifier can check | Example |
| --- | --- | --- |
| Can a write through another name damage this object? | `@reads`, `@modifies` and `@preserves` constrain effects on shared objects. Aliases refer to the same storage. | [Write through an alias](crates/tsrs_proof/tests/fixtures/proof-quality.ts) |
| Does the operation preserve the original object? | Reference equality, nested fields, cycles and collection entries can participate in one contract. | [Graph effects](crates/tsrs_proof/tests/fixtures/graph-effects.ts) |
| Will the recursion make progress? | A nonnegative measure must decrease at recursive calls, including calls between different functions. | [Mutual recursion](crates/tsrs_proof/tests/fixtures/inductive-effects.ts) |
| What if a proxy trap throws after a mutation? | Exceptional contracts can describe both the thrown value and the heap visible at the exceptional exit. | [Proxy completions](crates/tsrs_proof/tests/fixtures/proxy-completions.ts) |
| What happens if a thenable calls both callbacks? | Local adoption jobs model the first settlement, nested adoption, getter effects and deferred callbacks. | [Thenable traces](crates/tsrs_proof/tests/fixtures/thenables.ts) |
| Can the tool suggest a contract for existing code? | Scalar inference derives relations from branches and assignments. Collection inference tries heap facts, invariants and progress measures. | [Scalar relations](crates/tsrs_proof/tests/fixtures/inference-relations.ts) · [Heap inference](crates/tsrs_proof/tests/fixtures/progress.ts) |

### Let the verifier suggest a contract

The following example from [`progress.ts`](crates/tsrs_proof/tests/fixtures/progress.ts)
asks for inference without supplying a postcondition or a recursion measure.

```ts
// @collections infer
export function emptyCalls(a: unknown[]): unknown[] {
  if (a.length === 0) return a;
  a.pop();
  return emptyCalls(a);
}
```

The verifier derives and checks three useful facts.

```ts
// @decreases a.length
// @ensures result === a
// @ensures a.length === 0
```

The distinction between the last two is important. Returning a fresh empty array would satisfy
the length requirement on the drained input while breaking the identity guarantee for callers.
The inferred clauses appear in the report. You decide which ones belong in the public contract.

### When the scheduler gets to choose

In [`schedules.ts`](crates/tsrs_proof/tests/fixtures/schedules.ts), two task sources write different
objects to the same field. Each source is FIFO, but either source can run first. The contract
`result === first || result === second` holds for both orders.

Tighten it to `result === first`. One possible counterexample, shortened to the relevant values,
is shown below.

```text
first = object#5, second = object#6
job[0].turn = 0, job[1].turn = 1
result = object#6
```

The first job ran first and the second job overwrote it. The model gives you an order to reproduce
with [the concrete queue](tools/proof-queue.mjs) using `taskQueue({ order: ["left", "right"] })`.
Object numbers are local to the solver model.

**Can a promise stay pending forever?** The [`consume` example](crates/tsrs_proof/tests/fixtures/progress.ts)
allows the scheduler to choose the same handler every time. Each handler must settle the promise
or strictly reduce the number of pending items. A nonnegative length cannot decrease forever.
That argument covers every sequence of choices as long as the host keeps dispatching.
It makes no promise about a host that stops delivering work.

### Run the solver-backed examples

For symbolic collections, schedules and the optional arithmetic modes, set `TSRS_PROOF_Z3`
to the absolute path of a trusted Z3 executable or an installed `z3-solver` module directory.
The module route uses Node.js. From PowerShell in the repository root, run

```powershell
npm install --prefix target/proof-tools --ignore-scripts --no-save z3-solver@4.15.4
$env:TSRS_PROOF_Z3 = (Resolve-Path target/proof-tools/node_modules/z3-solver).Path
target/debug/tsrs --proof --proof-mode strict crates/tsrs_proof/tests/fixtures/progress.ts
target/debug/tsrs --proof --proof-mode strict crates/tsrs_proof/tests/fixtures/schedules.ts
```

See [checked inference](docs/PROOF.md#checked-inference), [static scheduling](docs/PROOF.md#static-scheduling-and-unknown-thenables)
and [settlement proofs](docs/PROOF.md#proving-promise-settlement) for the exact rules.

## From the editor to CI

1. **Start with one function.** The default `gradual` mode checks annotated functions and reports
   unverified ones. The [language server](docs/LSP.md#editor-setup) shows proof diagnostics for
   annotated files using the current editor snapshot.
2. **Make verification a build check.** Use `--proof-mode strict` for the files you want to cover.
   Every function must verify or be explicitly marked `@trusted`. Type errors, unsupported lowering
   and failed obligations produce a nonzero exit code.
3. **Review what changed.** Save `--proof-json` reports and [compare the trusted assumptions](docs/PROOF.md#checking-semantics-and-changes-in-trust).
   A newly trusted function is worth reviewing even when the build stays green.

### How much of the proof survives without trust?

An explicit contract can pass because a helper assumes the answer. Follow that dependency through
imports and see which guarantees survive a second check with local assumptions removed.

```sh
./target/debug/tsrs --proof --proof-quality --proof-strict-coverage increment.ts
./target/debug/tsrs --proof --proof-project-root src --proof-discover src/index.ts --proof-api-save target/api.json
./target/debug/tsrs --proof --proof-project-root src --proof-discover src/index.ts --proof-api-check target/api.json
```

The last two commands assume a library rooted at `src/index.ts`. Save once, then compare after editing.
An added assumption in a private helper can fail the API check even when every public signature stays the same.

[Explore Proof Quality, Contract Strength and inference](docs/proof/quality.md) or
[compare two implementations](docs/proof/quality.md#equivalence-checking). The scalar comparison
can show why adding zero changes a JavaScript result for `-0`. It requires [Z3](docs/PROOF.md#optional-z3-arithmetic).

For eligible single-file proofs you can save a certificate and check it again without repeating
proof search. Try it with the original `increment.ts`.

```sh
./target/debug/tsrs --proof --proof-save-certificates target/increment.json increment.ts
./target/debug/tsrs --proof --proof-replay-certificates target/increment.json increment.ts
```

Check the replay report for coverage. Trusted and uncertified functions are skipped.
See the [CLI guide](docs/PROOF.md#usage) for project verification, caching and instrumented JavaScript.

## Inspect a real execution

Some questions depend on a particular runtime. The [Node helpers](tools/proof-runtime.mjs) can
observe actual fulfillment or rejection, compare heap snapshots and replay recorded operations.
A deterministic replay can reconstruct native private fields, closures and revocable proxies
by running a fresh factory and the recorded calls again.

```sh
node --test tools/proof-runtime.test.mjs
```

Replay runs application code again, including getters and traps. Use isolated, deterministic
scenarios without external side effects. These observations describe individual runs.
[The runtime guide](docs/PROOF.md#concrete-graphs-and-schedules) explains which state can be
restored and which changes can escape observation.

## What Verified means

A successful proof establishes the specified properties of the verifier's intermediate
representation, under the selected model and assumptions. The contract determines what you learn.
A proof of the return value alone can leave a mutation unconstrained.

- **Scope matters.** The verifier accepts a [documented subset](docs/PROOF.md#extended-subset).
  Different modes support different features. Ordinary TypeScript projects can contain code outside it.
- **Trust is explicit.** A `@trusted` contract is an assumption. Solver-backed proofs also depend
  on Z3. Inspect `--proof-trusted-base` for per-function details.
- **Failure needs interpretation.** A counterexample can expose a real defect or an overly strong
  contract. A timeout, unsupported feature or unsuccessful proof search leaves the claim unresolved.
- **Keep testing the shipped program.** The compiler, JavaScript emitter and runtime remain in the
  [trusted base](docs/PROOF.md#trusted-base-and-limitations). Verification is experimental and
  does not establish end-to-end correctness of emitted JavaScript.

## Fast mode

`--fast` enables adaptive checker counts and extra caches. It can change diagnostics and exit status.
See [performance options](docs/USAGE.md#performance-options) before enabling it in CI.

## Documentation

- [Proof guide](docs/PROOF.md) · [Annotation reference](docs/PROOF.md#annotations) · [Executable fixtures](crates/tsrs_proof/tests/fixtures)
- [CLI usage](docs/USAGE.md) · [Editor setup](docs/LSP.md#editor-setup) · [Node API](docs/NODE_API.md)
- [Local packages](npm/README.md) · [Compatibility and known gaps](docs/COMPATIBILITY.md) · [Compiler defaults](docs/DEFAULTS.md)
- [Development and testing](CONTRIBUTING.md) · [Porting rules](docs/PORTING.md)

## License and attribution

This fork builds on the work of Max Schwenk, the tsrs contributors and the TypeScript team.
tsrs is a derivative of TypeScript (Copyright Microsoft Corporation). The bundled `lib.*.d.ts` files
come from TypeScript. See the [Apache-2.0 license](LICENSE) and [NOTICE](NOTICE).
This fork is independent of the upstream maintainers and Microsoft.
