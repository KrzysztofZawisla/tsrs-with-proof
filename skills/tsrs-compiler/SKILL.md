---
name: tsrs-compiler
description: Use when compiling TypeScript with the tsrs-with-proof fork, configuring tsconfig, checking types, emitting JavaScript or declarations, using watch mode, project references, LSP, the Node.js API, or a private Verdaccio registry.
---

# Use the tsrs compiler

## Select the right binary

Run these commands from the fork checkout. The default binary embeds the TypeScript libraries.

```sh
cargo build --profile dev -p tsrs_cli -p tsrs_testrunner
target/debug/tsrs --version
target/debug/tsrs --noEmit --target esnext crates/tsrs_proof/tests/fixtures/async.ts
```

In a consumer project, use the absolute path to this binary or run `npm exec --offline -- tsrs --version` after local installation. In the examples `tsrs` stands for the verified binary. Check the package origin in the lockfile and inspect `TSRS_BINARY`. The public package can have the same version. If you need proof support, confirm `--proof` works on a known fixture from the fork.

## Choose a compilation mode

Read the project scripts, the relevant `tsconfig.json`, `extends` and `references`. Identify the working directory. Start diagnostics with a type check. Run the variant appropriate to the task.

| Goal | Command |
| --- | --- |
| Check types without emitting JS or declarations | `tsrs -p ./tsconfig.json --noEmit` |
| Compile using project settings | `tsrs -p ./tsconfig.json` |
| Emit library declarations | `tsrs -p ./tsconfig.json --declaration --emitDeclarationOnly` |
| Build referenced projects | `tsrs -b ./tsconfig.json` |
| Watch a project or project graph | `tsrs --watch -p .` or `tsrs -b --watch` |
| Collect statistics | `tsrs -p . --noEmit --extendedDiagnostics` |
| Check an isolated file outside a configured project | `tsrs --noEmit --target esnext example.ts` |

Avoid combining `-p` with a file list. For individual files, check for a local tsconfig and inspect configuration selection diagnostics. The compiler does not support `--init`. When creating a configuration manually, match `module` and `moduleResolution` to the runtime.

Before emitting, check `noEmit`, `noEmitOnError`, `outDir`, `rootDir`, `declarationDir`, source maps and existing output files. Account for `.tsbuildinfo` writes in incremental builds. Check the resulting declaration exports from a consumer's perspective. After a watch edit, wait for the next build to finish.

## Diagnose differences

1. Record the version, command, exit code and first diagnostic with its location. For import errors inspect `paths`, `exports`, file extensions and project selection. Use `--traceResolution` as needed. For missing files inspect `include`, `exclude` and `--explainFiles`.
2. For suspected checker differences compare identical inputs in default and `--fast` modes. Check `TSRS_FAST` too. Checker order can affect diagnostics and exit status. Preserve `strict` and `skipLibCheck` unless a configuration change is justified.
3. Consult `docs/USAGE.md`, `docs/DEFAULTS.md` and the table in `docs/COMPATIBILITY.md`. For a compiler regression, minimize the example and follow the Go comparison procedure in `CONTRIBUTING.md`. Report emitted outputs and completed checks.

## Editor, API and tooling

- **LSP** — configure the editor to launch the selected binary with `--lsp -stdio`. Reserve stdout for the protocol. Check the working directory, project discovery and diagnostic requests. See `docs/LSP.md` for configuration and limitations.
- **Node.js** — after installing the package, import `API` from `tsrs/sync` or `tsrs/async`. Create a snapshot with `openProjects`, call `getConfiguredProject` with an absolute path and request `program.getSemanticDiagnostics` for the file. Refresh the snapshot after edits and call `api.close()` in `finally`. Await asynchronous operations. See `docs/NODE_API.md` for AST, filesystem and `tsserverPath` examples.
- **Lint** — `tsrs --lint` implements the protocol used by oxlint. See `npm/README.md` for integration. For contracts use the separate `tsrs --proof` mode described in `docs/PROOF.md`.

## Private packages

For distribution, read `npm/README.md`. Use a private Verdaccio registry with no public proxy for `tsrs` and `@tsrs/*`. These commands package Windows x64 binaries and rebuild `npm/dist`.

```sh
vp install --frozen-lockfile
cargo build --profile dev -p tsrs_cli --features noembed
node npm/build.mjs --binary x86_64-pc-windows-msvc=target/debug/tsrs.exe --pack
node npm/build.mjs --print-version
```

For other platforms choose the matching `TARGETS` entry in `npm/build.mjs`. The `noembed` binary needs the accompanying libraries. Rebuild the default binary before using it standalone after packaging.

Publish only when explicitly requested and only to the designated private registry. Read filenames from `npm/dist/packages.json`. Publish native packages first, then the launcher at the same version. Specify `--registry=http://localhost:4873` or the appropriate private URL on every `npm publish` and `npm install`. Keep optional dependencies enabled, pin the version and verify installation in a consumer project. Never publish this fork to the public npm registry.
