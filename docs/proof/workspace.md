# Workspace verification with `tsrs/proof`

Use the experimental Node library to check a selected set of TypeScript and JavaScript files against reviewed rules. The library ships in the main `tsrs` package. It runs the native verifier installed with that package. Importing the module alone does not scan files, start verification or load application code.

## What the library owns

The library resolves symbols, projects scalar policies, tracks direct callers, extracts local transfers and prepares the programs sent to the verifier. It also checks solver results, compares wiring and produces diagnostic reports. The consuming project chooses its files, groups, acceptance policy, resource budget and runtime samples. Keep approved contracts and baselines under review in that project.

| Evidence | What it establishes | Boundary |
| --- | --- | --- |
| Scalar policy | A closed body satisfies its clauses under the kernel's arithmetic and stated preconditions. A supported direct call to a guarded leaf must discharge its precondition. | Numbers use the kernel's integer model. A successful check alone gives no general IEEE-754 guarantee. |
| Local rule | At the selected point, the projected operation agrees with the reviewed transfer table for symbolic observations. | This says nothing about reachability, unselected operations, imported behavior, termination or scheduling. |
| Wiring | Policy calls, test references, import edges, decision fingerprints and reviewed rule digests match the baseline. | References do not establish that the referenced test ran. A digest is structural evidence only. |
| Runtime replay | The real default export satisfied the supported clauses on the enumerated inputs. | Coverage is finite. Loading the selected modules executes project code. Use a trusted workspace. |

## Build and install

Use the [local packaging workflow](../../npm/README.md) with the fork's pinned workspace dependencies. `npm/build.mjs` compiles the separate [workspace module](../../npm/tsrs/proof/src/index.ts) along with the synchronized SDK. To distinguish local builds, pass `--proof-version <revision>.<build>` with an 8–40 character hexadecimal revision and a positive counter. Keep a record of the source tree used for the build, including any uncommitted changes. The compiler's own version still describes the native source revision.

```sh
node npm/build.mjs --binary x86_64-unknown-linux-gnu=target/debug/tsrs --proof-version a8af017e.2 --pack
```

Publish only to your private Verdaccio registry. Publish each platform archive before the launcher and keep the `proof` tag separate from `latest`. Select the exact published version and registry in the consumer. Install the optional `typescript@6.0.3` peer in that same project. Its compiler API supplies the in-process syntax tree and type checker. The native TSRS backend still verifies all projected programs. Other SDK entry points can be used without the peer.

Use Node 24 or newer. CommonJS and ESM consumers can import `tsrs/proof`. Keep optional platform dependencies enabled. For ordinary package use, unset `TSRS_BINARY` so the launcher selects its matching executable.

For the Linux example above, a registry running on the same host can be used as follows. Use a fresh build number for a new release. Adjust the registry origin inside Docker. If publishing a binary returns HTTP 413, check the registry's `max_body_size` and any reverse proxy limit. The request includes a base64 encoding of the archive.

```sh
pnpm publish ./npm/dist/tsrs-linux-x64-gnu-7.1.0-proof.a8af017e.2.tgz --registry=http://localhost:4873/ --tag proof
pnpm publish ./npm/dist/tsrs-7.1.0-proof.a8af017e.2.tgz --registry=http://localhost:4873/ --tag proof
```

In the consuming project, direct `@tsrs:registry` in `.npmrc` to the same registry. Pin the launcher to its local tarball. For an existing monorepo that ships a public dependency on the standard compiler, a root pnpm override can pin this URL for workspace development while preserving the original dependency for consumers.

```sh
pnpm add --save-exact typescript@6.0.3 http://localhost:4873/tsrs/-/tsrs-7.1.0-proof.a8af017e.2.tgz
node -p "require('tsrs').version"
node -p "require.resolve('tsrs/proof')"
pnpm exec tsrs --version
```

Check the package version and the platform tarball integrity in the lockfile. The CLI reports the native compiler version, which can stay the same between two releases of the Node library.

## Start with one policy

Create three files side by side. This example uses a TypeScript module with erasable types and a project configured for ESM. The ordinary caller and the test both import the same binding.

```ts
// allowed.ts
// @ensures result == requested
// @total
const allowed = (requested: boolean): boolean => {
  return requested;
};
export default allowed;
```

```ts
// caller.ts
import allowed from "./allowed.ts";
export const live = allowed(true);
```

```ts
// allowed.test.ts
import assert from "node:assert/strict";
import allowed from "./allowed.ts";
assert.equal(allowed(false), false);
```

Save the following as `verify.mjs`. With a normal TypeScript workspace, supply a path to the project's `tsconfig.json` or leave the default. This small project can omit it.

```js
import { checkProofs } from "tsrs/proof";

const result = checkProofs({
  files: ["allowed.ts", "caller.ts", "allowed.test.ts"],
  tsconfig: false,
  mode: process.argv[2] ?? "verify",
  checks: { requireTestCalls: true, requireRuntimeCalls: true },
  limits: { batchSize: 300, timeoutMs: 8000, memoryMb: 384, processTimeoutMs: 120000 },
});
console.log(result.inventory);
```

1. Run `node verify.mjs initialize` in a project with neither baseline. Review `proof-api.candidate.json`, `proof-wiring.candidate.json` and `coverage/proofs.candidate.json`. Initialization refuses to bypass existing baselines.
2. After reviewing the intended guarantees, promote the first two files to `proof-api.json` and `proof-wiring.json`. Keep the report out of the accepted inputs.
3. Run `node verify.mjs`. Changing the return expression to `!requested` fails the scalar check. Changing the ordinary caller to pass `false` changes the wiring even though the body proof still passes.
4. For an intentional change use `node verify.mjs candidate`. This still checks the previously approved scalar API. Compare the candidate files with the accepted ones. Verification never promotes a candidate.

## Select a workspace

Pass relative source paths in `files`. `rootDir` defaults to the current working directory. Normalize the list before handing it to the API. Duplicate entries, paths outside the root and missing files fail discovery. The source list is explicit even when the TypeScript configuration contains `include` globs. File selection, including generated output exclusions, is part of the proof boundary. Continue running normal type checks and application tests.

A `classify(path)` callback returns a `scope` and one of `production`, `tooling`, `documentation`, `example` or `test`. The library recognizes declarations independently. By default, test, spec and fixture suffixes select tests. All other non-declarations belong to production scope `project`. Scopes used for proposal filenames must start with an ASCII letter or digit and use letters, digits, dots, underscores or hyphens.

The scalar projection accepts a top-level synchronous `const` arrow with an explicit scalar argument or a flat destructured options record, an explicit scalar return type and a block body. Use unique names, at least one `@ensures` and `@total`. It rejects unresolved captures, casts, hidden clauses and unsupported calls. A verified wrapper may forward a matching named input to a guarded leaf in its final return. The static check rejects unverified uses of guarded bindings. Direct test and runtime calls are required by default. A discarded policy decision fails the wiring check.

## Specify local behavior

For each remaining function or callback, keep selected properties in version 1 JSON pages under `proofs/functions`, or use `contractDirectory`. Call `proposeProofContracts(project)` to explore sites. It writes unverified suggestions to `coverage/function-proposals/`. A proposal can describe an implementation bug. Compare possible outcomes with the intended behavior before selecting a rule.

For example, the following page specifies the identity of the expression returned by `const copy = (item: string) => item` in `copy.ts`.

```json
{
  "version": 1,
  "modules": {
    "copy.ts": {
      "copy#1": [
        ["direct actions", 1, [{ "actions": [0, 0, 0, 0] }]],
        ["bind item", 1, ["argument 0"]],
        ["return via return", 1, ["value item"]]
      ]
    }
  }
}
```

Each rule identifies the operation, its one-based ordinal and the required outcomes with their guards. Each function needs its input bindings, arguments to projected policies, a direct action budget, budgets for each loop and at least one behavior property. The four counts refer to explicit call, write, suspension and throw sites per activation or loop round. The program can observe external values symbolically. Separate ports can have equal values, including aliases. A case split checks both regions against the same reviewed specification.

`analyzeProofWorkspace(project)` returns the inventory and local flows. Supply a map of root-relative paths to in-memory source strings in `overrides` for mutation checks. `checkProofs` refuses overrides. Use `loadFunctionContracts`, `prepareFlowObligations` and `runFlowBatch` for targeted checks. Use `verifyFunctionFlows` with a fresh temporary directory to verify a local-only inventory. The full `checkProofs` gate requires at least one scalar policy. It accepts a scalar-only project without a local specification directory and still rejects orphaned pages.

## Reports and execution

A failed check throws. A successful check returns the report and writes `coverage/proofs.json` in verification mode. Inspect `locations`, `localProofs.functions`, `inventory`, `groups` and `boundary`. Each local program records its source, tests, ports, fixed conditions and obligation count. The historical `unprovedFunctions` metric is scalar-only. Use `functionsWithoutVerifiedContracts` for functions missing both forms of evidence. Solver diagnostics are written to `coverage/proofs.failure.log` when available.

The strict solver runs one job at a time. Each process must verify every expected function and obligation independently, with no assumptions, trusted declarations or vacuous contracts. Defaults are 300 local programs per batch, 8000 ms and 384 MiB per solver invocation, and a 120-second process timeout. Container limits are separate.

Omit `runtime` for static checks. Set `runtime: {}` for directly loadable modules, or supply `runtime.register` with a project-resolvable Node preload. Each policy must be its module's named default export. The child uses the matching API snapshot and a 320 MiB V8 heap budget. Add sample boundaries via `runtime.samples.common` or `runtime.samples.policies[name]` with arrays `numbers` and `strings`. The replay rejects an unknown policy, unsupported formula, unsafe integer or more than 200,000 combinations for a single policy. See `coverage/policy-runtime.json` for per-policy comparisons. Candidate reports use a separate `.candidate.json` suffix.

## Maintain the library

Run from the fork root after installing the frozen workspace dependencies. Select a native verifier built from the same revision. A `noembed` binary needs its packaged default libraries alongside it.

```sh
export TSRS_BINARY="$PWD/target/debug/tsrs"
pnpm --filter tsrs-proof-workspace-build run build
pnpm --filter tsrs-proof-workspace-build run test
pnpm --filter tsrs-proof-workspace-build run verify
```

The [library's own reviewed rules](../../npm/tsrs/proof/contracts) cover selected implementation properties. They are checked separately from downstream project coverage. Changes to normalized expression text, including some parentheses or trailing commas, can require reviewing a rule even when the runtime behavior stays the same.
