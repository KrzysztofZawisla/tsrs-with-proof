# Local npm packages for tsrs-with-proof

This fork is distributed as source. Use the [standalone build](../README.md#build-and-run) for the CLI
or package your own build for a private registry. The package names match upstream.

## Local registry with Verdaccio

Use a fresh, dedicated [Verdaccio](https://www.verdaccio.org/) instance. In its existing
[`packages` section](https://www.verdaccio.org/docs/packages/), put these rules **before** the wildcard
rules. Leave out `proxy` for both names so a missing build cannot fall back to public npm.
Keep the other rules for unrelated dependencies.

```yaml
packages:
  'tsrs':
    access: $authenticated
    publish: $authenticated
  '@tsrs/*':
    access: $authenticated
    publish: $authenticated
```

Start or restart Verdaccio. The examples assume a local server at `http://localhost:4873` and an
existing account with publish access. [Sign in](https://www.verdaccio.org/docs/setup-npm/) with
`npm login --auth-type=legacy --registry=http://localhost:4873`. Use `npm adduser` with the same flags
to create an account if registration is enabled. Keep credentials out of the repository.

## Building packages locally

From the repository root, use rustup and [Vite+](https://viteplus.dev/guide/global-cli) for the
toolchain versions pinned in `rust-toolchain.toml`, `.node-version` and `package.json`.
This example builds for **Windows x64**.

```sh
vp install --frozen-lockfile
cargo build --profile dev -p tsrs_cli --features noembed
node npm/build.mjs --binary x86_64-pc-windows-msvc=target/debug/tsrs.exe --pack
node npm/build.mjs --print-version
```

The `noembed` binary needs the libraries staged alongside it. The packager rebuilds `npm/dist` and
writes tarball names to `npm/dist/packages.json`. On other hosts use the matching target from
[`TARGETS`](build.mjs), for example `x86_64-unknown-linux-gnu=target/debug/tsrs` on Linux x64
with glibc or `aarch64-apple-darwin=target/debug/tsrs` on Apple Silicon. Repeat `--binary` with
each prebuilt target in one run to support multiple platforms.

## Releasing

Publish only to your own registry. Publish each native package before the launcher, which lists
the supplied platforms as exact optional dependencies. Replace `7.1.0` with the printed version
and use the actual filenames from the build. Always specify the registry explicitly.

```sh
npm publish ./npm/dist/tsrs-win32-x64-7.1.0.tgz --registry=http://localhost:4873
npm publish ./npm/dist/tsrs-7.1.0.tgz --registry=http://localhost:4873
```

In the consuming project, use the same registry and keep optional dependencies enabled.

```sh
npm install --save-dev --save-exact tsrs@7.1.0 --registry=http://localhost:4873
npm exec --offline -- tsrs --version
npm exec --offline -- tsrs --proof increment.ts
```

Use the [sample contract](../README.md#try-a-contract) for `increment.ts`. If the project previously used
upstream, check the lockfile for public tarball URLs and ensure `TSRS_BINARY` is unset.
The version alone does not distinguish the fork. Use a fresh registry or a new coordinated version
for a different build of the same packages. Record the Git commit alongside each build.

## Package layout

| package | contents |
| --- | --- |
| `tsrs` | `bin/tsrs` (Node launcher), `bin/tsrs-lint` (the same launcher with `--lint`), `lib/` (binary lookup, `version.cjs`), `dist/` + `vendor/` (the JavaScript API, see below), `optionalDependencies` on every platform package |
| `@tsrs/<os>-<arch>[-<libc>]` | the `tsrs` binary and default TypeScript libraries for one platform, with `os`/`cpu` (and `libc: glibc` or `musl` on Linux) so package managers install only the matching one |
| `@tsrs/wasm` | the WebAssembly module (`npm/tsrs-wasm`, notes/wasm-build.md): a `tsrs-wasm` command and a `tsc()` API for Node 22+ and browsers, single-threaded; no platform packages |

Native platforms: `darwin-arm64`, `darwin-x64`, `linux-x64-gnu`, `linux-arm64-gnu`, `linux-x64-musl`,
`linux-arm64-musl`, `win32-x64` and `win32-arm64`. Intel macOS and Windows x64 joined the current platform set in
0.20.0, Windows ARM64 in 0.25.0.
See the [compatibility table](../docs/COMPATIBILITY.md#what-it-does-and-doesnt-do) for platform limitations.

The main package name is set in `npm/tsrs/package.json`; platform packages are `@tsrs/<os>-<cpu>` with `-gnu` or
`-musl` on Linux. The launcher derives that name from the current platform, architecture and libc at runtime.

The repository's root `README.md` is also the main package README. `npm/build.mjs` copies it into the staged package.

## Compiler defaults and fast mode

Since 0.20.0, tsrs uses the pinned TypeScript checker defaults. `--fast` or `TSRS_FAST=1` opts into
adaptive checker counts, lazy members, additional caches and eligible memory-saving modes; `--fast false`
overrides the environment preset. Known cases can change diagnostics and exit status, resource use and compiler
counters; switching modes can invalidate incremental caches. The launcher forwards CLI arguments and environment
variables to the compiler. See the [main README](../README.md#fast-mode) and
[performance options](../docs/USAGE.md#performance-options) for side effects and per-feature overrides.

Default mode preserves TypeScript's checker behavior, including its known diagnostic sensitivity to changes
in checker count or file order. This sensitivity is inherited from TypeScript itself.

## How the launcher finds the binary

`bin/tsrs` -> `lib/tsrs.js` -> `lib/getExePath.js`:

(`bin/tsrs` is a CommonJS stub, via `bin/package.json`, that imports the ESM launcher: Node 16 cannot run an
extensionless ES module in a `"type": "module"` package. The launcher needs Node 16.20.0 or later. The JS API's
clients load Node's modules through `process.getBuiltinModule`, so starting or connecting to a server needs Node
20.16 or later on 20.x, or 22.3 or later (22.0 to 22.2 lack it), as upstream's does; see
[docs/NODE_API.md](../docs/NODE_API.md). `npm/sdk/smoke-consumer.mjs --node
<path>` checks the launcher and the JS API on each given Node.)

1. `TSRS_BINARY` set: run that file (for local builds: `TSRS_BINARY=$PWD/target/debug/tsrs pnpm exec tsrs ...`).
2. Otherwise resolve `@tsrs/<process.platform>-<process.arch>[-<libc>]/package.json` from the launcher's own location (with
   pnpm that is the sibling link in `node_modules/.pnpm/<main>/node_modules/`), and run `tsrs`/`tsrs.exe` next to it.
   Linux libc detection follows Oxc's ldd/report probes to choose `-gnu` or `-musl`.
   If that fails, exit 1 with a message naming the missing optional dependency (or listing the supported platforms).
3. Like TypeScript's `tsc`, on Node >= 22.15 the launcher `execve`s the binary (no Node process left, signals and the
   exit code are the binary's own). On older Node and on Windows it spawns the binary, forwards SIGINT/SIGTERM/SIGHUP/
   SIGQUIT/SIGBREAK, and exits with the binary's code or re-raises its terminating signal.

`require("tsrs")` returns `{ version, typescriptVersion, typescriptCommit }` (TypeScript's
`lib/version.cjs` pattern).

## JS API (`sync`, `async`, `ast`, and related exports)

`npm/tsrs/src`, `npm/tsrs/schemas`, `npm/tsrs/vendor` (vscode-jsonrpc, MIT, with its license) and `npm/tsrs/test` are TypeScript 7's JS API
package (`packages/typescript` in microsoft/TypeScript) at the SDK commit, copied by `npm/sdk/sync-upstream.mjs`
(byte for byte, except a few listed test edits; `npm/tsrs/UPSTREAM.json` holds the commit and sha256 of every file).
The SDK and compiler both follow `752806420946` (`typescript@7.1.1-rc`). The completed
[#623 source upgrade](../notes/typescript-623-ports.md),
[beta follow-up](../notes/typescript-7.1-beta-ports.md) and
[nightly catch-up](../notes/typescript-7.1-nightly-ports.md) record the migration.

The package exports `tsrs/sync`, `tsrs/async`, `tsrs/ast`, `tsrs/vscode` and related upstream beta subpaths,
plus the `tsconfig` and `jsconfig` JSON schemas. Deprecated SDK aliases are removed; package builds strip
internal declarations and validate the emitted declarations. The API includes typed paths, an enum-valued
`caseSensitivity` handshake, and project checker queries for merged symbols, declaration/node symbols and parents.
Sync generator instances are single-use, including across completed batch calls. `TS_API_TIMING_DIR` enables
timing collection in either client and writes one JSON snapshot on `close()`. See
[Node API usage and migration](../docs/NODE_API.md#javascript-api) for the supported entry points and examples.

The VS Code module loader resolves imports from the selected package manifest. tsrs supplies the loader and SDK
types; the VS Code extension runtime and its initialization/restart lifecycle are separate.

When explicitly advancing the TypeScript source pin, follow the [reference workflow](../CONTRIBUTING.md#reference-compiler)
and run `vp run sdk:sync --source-commit <sha>`. `vp run sdk:sync --check` verifies the revision recorded in
`UPSTREAM.json` and fails if the copy drifted.

```sh
vp install --frozen-lockfile
vp run npm:build --sdk-only                # npm/tsrs/src -> npm/tsrs/dist
(cd npm/tsrs && TSRS_BINARY=/path/to/server node --conditions @typescript/source --test 'test/**/*.test.ts')
vp run sdk:smoke                          # after npm:build --pack: installed-package CLI and API checks
vp run sdk:coverage --server tsgo=/path/to/pinned/tsgo --server tsrs=target/debug/tsrs  # -> npm/sdk/METHODS.md
```

The tests and the inventory can run against a tsgo built and verified using the
[reference compiler workflow](../CONTRIBUTING.md#reference-compiler). The SDK spawns `getExePath()`
(so `TSRS_BINARY` applies) unless the caller passes `tsserverPath`.

Deliberate patches (the only differences from the recorded SDK sources; each patch file explains itself, and
`sync-upstream.mjs` applies them strictly and records the original sha256 in `UPSTREAM.json` `patchedFiles`):

- `npm/sdk/patches/async-client-connection-loss.patch` (`src/api/async/client.ts`): upstream, if the server dies or
  closes the connection while the async client is open, in-flight and queued requests never settle. Now every
  pending and later request rejects with an `Error` whose message starts with `API server connection lost: `.
  The patch preserves upstream's idempotent `close()` and timing-dump behavior; `close()` after a crash rejects
  promptly with that error if it had snapshots to release.
- `npm/sdk/patches/vscode-jsonrpc-msgpack-version.patch`: keeps tsrs's existing vendored development dependency
  adjustment when the upstream SDK copy advances.

The sync client is unpatched: after a server crash its next call throws at once with the raw pipe error.
`npm/sdk/smoke/consumer.mjs` kills the real server with work in flight to cover all of this (the unpatched
package hangs those requests; the vendored vscode-jsonrpc 10.0.0 already keeps a request written to a dead
server from becoming an unhandled rejection, which tsrs patched in 9.0.2).

Wire contract the server has to speak (from the pinned `tsc/cmd/tsc/api.go`, `tsc/internal/ipc`, `src/api/options.ts`):

- argv: `--api [--async] --cwd <dir> --useCaseSensitiveFileNames=<bool> [--callbacks=<names>] [--timing]
  [--runExternalCode] [--pipe <path>]` (`--pipe` only on Windows for the spawned sync client). On Unix, the optional
  `--pipe` argument names a new private directory and the client connects to `<path>/socket`; on Windows it names a
  current-user-only named pipe. stdout carries only protocol bytes; stderr is inherited.
- sync: every message is a MessagePack 3-array `[uint8 type, bin method, bin payload]`; types 1 request, 2 callback
  response, 3 callback error (client to server), 4 response, 5 error, 6 callback call (server to client). Payloads are
  JSON text, except binary responses (`getSourceFile` and friends: the AST encoding, protocol version 9 in the top
  byte of the metadata word).
- async: JSON-RPC 2.0 with `Content-Length` framing; filesystem callbacks are server-to-client requests.
- handshake: the first request is `initialize` with params `null`; the result is
  `{"caseSensitivity": <0 or 1>, "currentDirectory": "<cwd>"}` (`0` is insensitive, `1` is sensitive).
  There is no version negotiation: client and server must come from the same commit.

## Type-aware linting

`tsrs --lint` runs the type-aware linter that oxlint drives (tsgolint's headless protocol; all pinned tsgolint rules,
see [progress](../crates/tsrs_lint/tests/baselines/PROGRESS.md)). The `tsrs-lint` command is the launcher with `--lint`
added, so `OXLINT_TSGOLINT_PATH=node_modules/.bin/tsrs-lint oxlint --type-aware` uses it: oxlint runs `<path> headless ...`,
which the bare `tsrs` would read as a root file.
