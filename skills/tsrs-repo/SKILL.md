---
name: tsrs-repo
description: Use when working on the tsrs-with-proof repository, porting Go to Rust, fixing regressions, extending the proof engine, adding tests, measuring performance, or preparing changes for review.
---

# Develop tsrs-with-proof

Work from the repository root. Read `AGENTS.md`, instructions covering the target directory and `CONTRIBUTING.md`. Check `git status --short` and existing changes in the files you plan to edit. Preserve the user's work. For Rust changes follow `docs/RUST.md` and `docs/PORTING.md`.

## Locate the relevant component

| Behavior | Starting point |
| --- | --- |
| Options and mode selection | `crates/tsrs_cli/src/main.rs`, `docs/USAGE.md` |
| Syntax and binding | `tsrs_scanner`, `tsrs_parser`, `tsrs_ast`, `tsrs_binder`, `docs/AST.md` |
| Types and diagnostics | `tsrs_checker`, `tsrs_diagnostics`, `docs/CHECKER.md` |
| Emit and source maps | `tsrs_transformers`, `tsrs_printer`, `docs/EMIT.md` |
| Projects and editors | `tsrs_project`, `tsrs_ls`, `tsrs_lsp`, `tsrs_api`, `docs/LSP.md` and `docs/NODE_API.md` |
| Proofs | `crates/tsrs_proof/src/`, `docs/PROOF.md`, `docs/proof/quality.md`, `tools/proof-runtime.mjs` |

For a port, find the corresponding package in `docs/PORTING.md`. Trace the input to the first divergence. Preserve Go's operation and diagnostic order. For generated code, edit the generator, regenerate with its `--write` mode and run `tools/gen-check.sh`. See `tools/SCRIPTS.md` for the tool catalog.

## Verify the TypeScript reference

Before reproducing or fixing a bug, verify the `ts-ref` checkout. If missing, follow “Reference compiler” in `CONTRIBUTING.md`. Use the revision pinned in `Cargo.toml`. Run this PowerShell check after installing dependencies with `vp install --frozen-lockfile`.

```powershell
$pin = node npm/build.mjs --print-typescript-commit
if ($LASTEXITCODE -ne 0 -or !$pin) { throw "Could not read the pinned TypeScript revision" }
if (!(Test-Path ts-ref/.git)) { throw "Set up ts-ref as described in CONTRIBUTING.md" }
$head = git -C ts-ref rev-parse HEAD
if ($LASTEXITCODE -ne 0 -or $head -ne $pin) { throw "The ts-ref revision differs from the pin" }
git -C ts-ref diff --exit-code HEAD -- tsc packages/typescript
if ($LASTEXITCODE -ne 0) { throw "Check the reference source tree" }
$reference = node tools/lib/typescript-reference.mjs --binary
if ($LASTEXITCODE -ne 0 -or !$reference) { throw "Could not locate the matching Go compiler" }
& $reference --version
```

Compare identical files, configuration, paths, input order and checker mode. For diagnostics compare code, span, text and order. For emit include declarations and maps. Preserve reference sources and investigate differences before updating expectations. If the reference is unavailable, state which compatibility checks remain unverified.

## Build and select tests

```sh
cargo build --profile dev -p tsrs_cli -p tsrs_testrunner
target/debug/tsrs --version
```

Start with the smallest example that exercises the change, then widen coverage. Replace `FILTER` with an existing case name and confirm that the selection ran.

- **Compiler** — prefer a `testdata/regressions` or conformance fixture. Run `target/debug/tsrs-test run --filter FILTER` and inspect `target/debug/tsrs-test show SUITE/NAME`. Use `tools/regressions.sh target/debug/tsrs` in Bash for regressions. Run `target/debug/tsrs-test run --suite all --baselines all` for full baseline comparison. Use `cargo run --profile dev -p tsrs_determinism -- conformance` for both modes and determinism.
- **LSP** — select a Fourslash case. Run `cargo build --profile dev -p tsrs_fourslash_server` and check `.github/scripts/go-fourslash-gate.sh` as described in `docs/LSP.md`.
- **Rust** — use an existing file or register a module under `tests/integration/` in `main.rs`. Keep `test = false`. Do not add tests under `src`. The existing exception is `tsrs_wasm`. Isolate process-wide state changes in a child process. Run `cargo test --locked -p tsrs_cli --test integration` for the CLI or substitute the relevant crate. Use `cargo test --locked` for the workspace.
- **Tooling** — write new scripts and automation in JavaScript. Validate each script directly on an example. Repository rules exclude adding tests for tooling scripts.

## Extend the verifier

Separate TypeScript behavior from fork extensions. Trace annotation parsing, lowering to the intermediate representation, obligation generation, kernel or SMT results and CLI reporting. For semantic changes check cache keys, certificates and replay.

Choose paired cases from `crates/tsrs_proof/tests/fixtures/`. One should pass and the other should violate a specific guarantee. Confirm that the latter reaches the intended obligation. For JS model changes check aliases, effect order, exceptions and unsupported cases. Preserve the distinction between an unknown result and a verified property.

Configure `TSRS_PROOF_Z3` as described in `docs/PROOF.md` and select the relevant checks.

```sh
cargo test --locked -p tsrs_proof --test integration
cargo test --locked -p tsrs_cli --test integration proof::
node --test tools/proof-runtime.test.mjs
```

## Before handing off changes

```sh
cargo fmt --all -- --check
cargo check
cargo clippy --all-targets --config 'build.warnings="deny"'
node tools/lint/source.mjs
git diff --check
git status --short
```

- Fix warnings in your changes. For an intentional exception use a narrow `#[expect(clippy::lint, reason = "...")]` following `docs/RUST.md`.
- Update `docs/COMPATIBILITY.md` with evidence when capabilities, gaps, defaults or cited counts change. Edit README files only on explicit request.
- Before optimizing, consult `notes/`, `notes/perf-round2-followups.md` and `docs/RUST.md`. Measure with `--release` and `bench/projects.json`. Compare retired instructions and peak RSS under consistent conditions. Include wall time for speed claims and report regressions.
- Report completed tests, skipped checks and pre-existing issues separately. Refer to private sources only as a large private monorepo. Omit names, paths, sizes and code excerpts.
