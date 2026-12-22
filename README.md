# tsrs-with-proof

An independent fork of [oxc-project/tsrs](https://github.com/oxc-project/tsrs), the Rust port of the
TypeScript 7 compiler and language server. This fork adds experimental contract verification through
`tsrs --proof` and proof diagnostics in the editor.

**Build this fork from source.** We do not publish it to the public npm registry. The public `tsrs`
package belongs to upstream. To share a build with your projects, follow the
[local Verdaccio guide](npm/README.md#local-registry-with-verdaccio).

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

On Windows the executable is `target\debug\tsrs.exe`. The default build embeds the TypeScript libraries.
You can run it directly without Node.js or a registry. To type-check an existing project, run
`./target/debug/tsrs -p path/to/project --noEmit` from the checkout.

## Try a contract

Save this as `increment.ts` in the repository root.

```ts
// @requires x >= 0
// @ensures result == old(x) + 1
// @total
export async function increment(x: number): Promise<number> {
  return (await x) + 1;
}
```

```sh
./target/debug/tsrs --proof increment.ts
./target/debug/tsrs --proof --proof-list-obligations increment.ts
```

The precondition restricts the input to nonnegative values. The postcondition says the resolved result
is one greater than the original input. Change the return expression to `(await x) + 2` and run the
first command again to see the failed postcondition.

The verifier checks a restricted model of TypeScript. It does not prove the correctness of emitted
JavaScript, the compiler or the runtime. See the [proof guide](docs/PROOF.md) for supported constructs,
trusted assumptions, multi-file projects, certificate replay, caching and runtime checks.

The [effect contracts and diagnostics guide](docs/PROOF.md#effect-contracts-and-proof-diagnostics)
shows how to check writes through aliases, interpret Z3 counterexamples and try
checked inference with the [examples](crates/tsrs_proof/tests/fixtures/proof-quality.ts).

[Graph and scheduling examples](crates/tsrs_proof/tests/fixtures/graph-effects.ts) cover
nested effect contracts and thenable adoption. For [concrete observations](docs/PROOF.md#concrete-graphs-and-schedules),
run `node --test tools/proof-runtime.test.mjs`.

## Fast mode

`--fast` enables adaptive checker counts and extra caches. It can change diagnostics and exit status.
See [performance options](docs/USAGE.md#performance-options) before enabling it in CI.

## Documentation

- [CLI usage](docs/USAGE.md) and [editor setup](docs/LSP.md#editor-setup)
- [Local packages](npm/README.md) and [Node API](docs/NODE_API.md)
- [Compatibility and known gaps](docs/COMPATIBILITY.md) and [compiler defaults](docs/DEFAULTS.md)
- [Development and testing](CONTRIBUTING.md) and [porting rules](docs/PORTING.md)

## License and attribution

This fork builds on the work of Max Schwenk, the tsrs contributors and the TypeScript team.
tsrs is a derivative of TypeScript (Copyright Microsoft Corporation). The bundled `lib.*.d.ts` files
come from TypeScript. See the [Apache-2.0 license](LICENSE) and [NOTICE](NOTICE).
This fork is independent of the upstream maintainers and Microsoft.
