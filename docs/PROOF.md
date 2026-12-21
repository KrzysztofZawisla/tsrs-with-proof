# Gradual verification and proof-carrying compilation

`tsrs --proof` is an experimental verification mode for a small TypeScript
subset.  It is inspired by Rattle's combination of contracts, proof
obligations, a small trusted kernel and a verified backend, but it is a first
vertical slice: it verifies the subset's IR and a tiny bytecode backend, and
emits JavaScript with runtime contract checks; it does not verify the
TypeScript compiler, the emitted JavaScript, or a JavaScript engine.

It is not part of TypeScript conformance and is not a production verification
tool.

## Usage

```sh
tsrs --proof [--proof-mode gradual|strict|off] [--proof-emit-js out.js] file.ts...
```

`--proof-mode`:

* `gradual` (default): functions with contracts or `@verified` are checked;
  `@trusted` functions contribute their contracts as axioms; other functions
  are reported as unverified.
* `strict`: every function must be verified or `@trusted`; calls to unverified
  functions are errors.
* `off`: do not verify; report every function as unverified.

The command exits non-zero if a file cannot be lowered, a proof obligation
fails, or a function is rejected in strict mode.

`--proof-emit-js out.js` writes JavaScript for the verified subset with
runtime checks.  It expects exactly one input file.  The emitted JavaScript is
a separate prototype emitter, not the normal `tsrs` emitter; normal TypeScript
compilation is unchanged.

## Annotations

Annotations are comments immediately before a function, loop or statement:

```ts
// @requires x >= 0
// @ensures result >= 0
// @total
function abs(x: number): number {
  if (x < 0) {
    return -x;
  }
  return x;
}
```

| annotation | where | meaning |
| --- | --- | --- |
| `@requires <formula>` | function | precondition, assumed in the body and proved at call sites |
| `@ensures <formula>` | function | postcondition, proved at every `return`; `result` is the return value and `old(x)` is the parameter's entry value |
| `@invariant <formula>` | before `while` | loop invariant; multiple annotations are conjoined |
| `@decreases <num-expr>` | before `while` | termination measure; required for `@total` loops |
| `@assert <formula>` | before a statement | proof obligation; the formula is assumed afterwards |
| `@assume <formula>` | before a statement | adds an assumption and records an axiom |
| `@trusted` | function | the body is not checked; the contract is an axiom |
| `@verified` | function | verify the function even without contracts |
| `@total` | function | termination and no-panic obligations |
| `@never_panics` | function | no-panic obligations (division by zero in the subset) |

Formulas use `true`, `false`, integer literals, variables, `result`, `old(x)`,
`+`, `-`, `*`, `/`, comparisons, `&&`, `||`, `!`, `=>` and `<=>`.

## Supported subset

The current front end accepts:

* top-level function declarations (including `export function`) with
  `number`, `boolean` or `void` parameters and return types; a UTF-8 BOM is
  tolerated;
* `async function` and `export async function` with the same parameters.
  The return annotation can be `Promise<T>` or the prototype's shorthand
  `T` for `number`, `boolean` or `void`. In either spelling the function
  returns a Promise in JavaScript and `result` denotes the resolved value;
* `await` inside async functions, including in arguments, arithmetic,
  conditions, switch cases, string operations, array elements, top-level
  conditionals, `return` and `throw`. Every async call must have its own
  direct `await`. Parentheses, type assertions and non-null assertions are
  transparent, so `await (f() as number)`, `await f()!` and
  `await await f()` are accepted. Use `(await f()) + 1` for arithmetic.
  In `await (f() + 1)` the addition would use a Promise, so lowering fails.
  An array access can await the local receiver or literal index, as in
  `(await a)[await 0]`. Dynamic indices remain unsupported;
* `let`/`const` declarations with an initializer, assignment, `if`/`else`,
  `while`, classic `for`, `do`, `return`, direct function calls, `@assert` and
  `@assume`;
* prefix/postfix `++`/`--` as statements;
* `break` and `continue` inside loops;
* `switch` with numeric or boolean cases, an optional `default` anywhere
  (when no case matches, execution starts at `default` and falls through to
  following cases), general fallthrough (a case without
  `break`/`return`/`continue` continues into the next case), and `break` in
  the middle of a case rejected;
* `?:` conditional expressions at the top level of a `let`, assignment,
  `return` or expression statement; a `let` initializer needs a type
  annotation or branches with known numeric/boolean types;
* `throw` with an expression from the verified subset or
  `new Error("message")`; a `throw` terminates the current path, so
  `@ensures` applies to normal returns only;
* `try`/`catch`/`finally` and `try`/`finally`; a caught `throw` of a number or
  boolean binds the catch parameter to a fresh symbolic value of that type,
  while `throw new Error(...)` leaves the catch parameter unbound (using it is
  an error); catch parameters cannot shadow existing variables; `finally`
  executes on every path (including `return`, `throw`, `break` and `continue`
  paths); an abrupt completion inside `finally` (`return`, `throw`, `break`,
  `continue`) overrides the pending completion, while normal completion
  preserves it;
* built-in `Math.abs`, `Math.min`, `Math.max`, `Math.floor`, `Math.ceil`,
  `Math.round`, `Math.sign`, `Math.trunc`, `Math.sqrt`, `Math.cbrt`, `Math.exp`,
  `Math.sin`, `Math.cos`, `Math.log`, `Math.log2`, `Math.log10` and
  `Math.log1p`, `Math.atan`, `Math.asin`, `Math.acos`, `Math.atan2` and
  `Math.hypot` with defining axioms (`Math.abs(x) >= 0` and
  `Math.abs(x) == x || Math.abs(x) == -x`, `Math.exp(x) > 0`,
  `-1 <= Math.sin(x) <= 1`, `x >= 1 => Math.log(x) >= 0`,
  `-2 < Math.atan(x) < 2`, `Math.hypot(x, y) >= x`, etc.);
* built-in constants `Math.PI` (`3 < Math.PI < 4`), `Math.E` (`2 < Math.E < 3`),
  `Math.SQRT2` (`1 < Math.SQRT2 < 2`), `Math.SQRT1_2` (`0 < Math.SQRT1_2 < 1`),
  `Math.LN2` (`0 < Math.LN2 < 1`), `Math.LN10` (`2 < Math.LN10 < 3`),
  `Math.LOG2E` (`1 < Math.LOG2E < 2`) and `Math.LOG10E`
  (`0 < Math.LOG10E < 1`);
* fixed-size numeric arrays (`number[]`): array literals, constant indexing
  `a[i]`, `.length`, element assignment `a[i] = e` and conditional element
  assignment `a[i] = flag ? e1 : e2`, and array reads inside loops; arrays
  are local variables only (no array parameters, returns, copies, dynamic
  indices or `push`/`pop`);
* `for-of` and, in async functions, `for await (... of ...)` over an array
  literal (`for (const x of [1, 2, 3])` or a string
  array literal `for (const x of ["a", "b"])`), a string literal
  (`for (const c of "abc")`), a local `number[]`/`string[]` variable, or a
  local string variable. Plain literals are unrolled at lowering. Variable
  iterables are expanded during symbolic execution from the concrete array or
  string value on each path (the iterable is snapshotted at loop entry, so
  reassigning a string or `string[]` variable inside the loop does not change
  the iteration). Whole-array reassignment of `number[]` remains unsupported;
  string loop variables support string equality/concatenation, `.length`,
  indexing, string methods and `switch`; `break`/`continue` in both forms
  are supported via generated flags. Both forms reject mixed string/number
  elements, boolean elements, element assignment to the iterable array
  inside the loop and loop annotations;
* local string variables (`let s = "abc"`), string literals, `.length`
  (UTF-16 code units), string assignment and conditional string initializers,
  string equality/inequality between string expressions (variables, literals,
  method results, indexing, concatenation), string concatenation between
  string expressions (variables, literals, method results, indexing, nested
  concatenation), boolean equality between boolean variables/method results,
  constant string indexing `s[i]` for ASCII strings (bounds checked, usable in
  concatenation and equality), and ASCII string methods `charAt`, `at`, `startsWith`,
  `endsWith`, `includes`, `indexOf`, `lastIndexOf`, `toUpperCase`,
  `toLowerCase`, `trim`, `trimStart`, `trimEnd`, `trimLeft`, `trimRight`,
  `substring`, `slice`, `substr`, `repeat`, `concat`, `replace`, `replaceAll`,
  `split`, `padStart`, `padEnd`, `charCodeAt`, `codePointAt`, `localeCompare`,
  `normalize`, `toString` and `valueOf` (constant numeric/string arguments;
  `substr` takes 1-2 arguments, `at`/`codePointAt` 1 argument, `trimLeft`/
  `trimRight` 0 arguments; `normalize` takes 0 or 1 constant string argument
  (`"NFC"`, `"NFD"`, `"NFKC"` or `"NFKD"`; invalid forms are reported); `concat`
  takes 0 or more string arguments, including
  string variables; `replace`/`replaceAll` accept string search/replacement
  arguments (including string variables); replacement patterns `$$`, `$&`,
  `` $` `` and `$'` are modeled, while `$n`/`$<name>` are literal for string
  search; empty-search semantics match JavaScript; search strings may contain
  `$` literally; `at` accepts a constant numeric index, negative
  indices count from the end, and out-of-bounds indices are reported (JavaScript
  returns `undefined` there); `startsWith`/`endsWith`/`includes`/`indexOf`/
  `lastIndexOf` take 1-2 arguments with an optional constant numeric position
  clamped to `[0, length]`, and empty-search semantics match JavaScript; string-
  `split` takes 0-2 arguments: an optional string separator (including a string
  variable) and an optional constant non-negative limit (at most 1000); no
  separator returns `[s]`, an empty separator splits into ASCII characters, and
  limit 0 returns `[]`; `split` works on string expressions (string literals,
  string variables, string method results, string indexing and nested `split`),
  e.g. `"a,b".split(",")`, `s.toUpperCase().split(",")` and
  `parts[0].split(",")`; split results can be indexed directly with a constant
  index (`s.split(",")[0]`, `"a,b".split(",")[1]`, `parts[0].split(",")[0]`,
  `s.toUpperCase().split(",")[0]`), bounds checked, and used in
  equality/concatenation/methods/`switch`/assignment; string-
  returning method results can be used directly
  in string equality/concatenation, e.g. `s.charAt(0) == "a"` or
  `s.charAt(0) + "x"`, and `.length` on string expressions such as
  `s.charAt(0).length`, `s[0].length`, `("a" + "b").length` and `"abc".length`),
  and `new Error(...)` with a string expression (literal, variable,
  concatenation, string method result or string index), and nested
  string-returning methods such as `s.charAt(0).toUpperCase()`,
  `s.toUpperCase().charAt(0)`, `s.trim().toLowerCase()`, `s[0].toUpperCase()`,
  `s.substring(1, 2).toUpperCase()` and `"abc".toUpperCase()`, plus nested
  boolean/number string methods such as `s.charAt(0).startsWith("a")`,
  `s.toUpperCase().endsWith("C")`, `s.toUpperCase().includes("B")`,
  `s.toUpperCase().indexOf("B")`, `s.toUpperCase().lastIndexOf("B")`,
  `s.toUpperCase().charCodeAt(0)` and `s.toUpperCase().localeCompare("ABC")`;
  string `switch` with string literal cases (`switch (s) { case "abc": ... }`,
  `switch (s.charAt(0))`, `switch (s.toUpperCase().charAt(0))`,
  `switch (s[0])`, `switch (s + "x")`, `switch ("abc")`) and string case
  expressions that are string literals, string variables (inferred from a
  string literal or annotated), string indexing (`case s[0]`), concatenations,
  string-returning method calls or nested string-returning methods
  (`case "a" + "bc"`, `case s.charAt(0) + "bc"`, `case s.toUpperCase()`,
  `case s.toUpperCase().charAt(0) + "BC"`), plus numeric switch with numeric
  variable or array-index cases; local `string[]` arrays (string array literals
  and `split` results) with `.length`, constant indexing, string methods on
  elements, equality/concatenation, `switch`, loop reads, and assignment
  outside loops (array literal, `split` result or conditional assignment),
  plus element assignment `parts[0] = "c"` and conditional element assignment
  `parts[0] = flag ? "c" : "d"` (constant index, string values, bounds
  checked);
  string
  parameters/returns, string plus number,
  non-ASCII string indexing, string literal indexing, dynamic string indices,
  string index assignment, unsupported string methods, nested methods on
  non-string expressions, `.length` on non-string expressions, `new Error` with
  a non-string expression, string switch cases that are numbers, booleans,
  `.length` or boolean/number methods, switch on a number with a string case,
  switch on a string with a number/boolean case, conditional switch
  expressions, mixed-type equality/concatenation (string with number/boolean,
  boolean with number/string), `match`/`search`/`toLocaleUpperCase`/
  `toLocaleLowerCase`, invalid/non-string normalization forms, extra arguments
  to `normalize`, `trimLeft`/`trimRight` with arguments,
  `at`/`codePointAt`/`substr` with extra arguments, `at` with a non-constant
  index or out-of-bounds/non-ASCII index, extra arguments to `startsWith`/
  `endsWith`/`includes`/`indexOf`/`lastIndexOf`, non-constant position
  arguments, non-string arguments to `concat`, non-ASCII `concat`, string
  variables assigned in loops, string array parameters/returns/assignment in
  loops/element assignment in loops/non-string element assignment/copy/dynamic
  indexing, `split` with more than 2
  arguments, non-string separator, non-constant/negative/too-large limit or
  non-ASCII input, split result indexing with a non-constant or out-of-bounds
  index and strings in contracts
  are rejected;
* numeric and boolean expressions with linear arithmetic, comparisons,
  boolean operators and direct calls;
* `@invariant` and `@decreases` on `while` loops.

It rejects duplicate function names, generators (including async generators), Promise parameters
and locals, Promise return types on synchronous functions, nested Promises,
async calls without a direct `await`, and `await` or `for await` outside
async functions. These lowering checks apply even to `@trusted` bodies and
in `off` mode. It also rejects `for-in` loops, mixed string/number or boolean
elements in either form of `for-of`, element assignment to the iterable
array inside the loop, loop annotations on either form,
`try` without `catch` or `finally`, classes,
destructuring, nested conditional expressions, method calls other than the
supported `Math.*` built-ins and string methods, property access other than the
supported `Math` constants and `.length`, string parameters/returns, string
plus number, non-ASCII string indexing, string literal indexing, dynamic string
indices, string index assignment, unsupported string methods, nested methods on
non-string expressions, `.length` on non-string expressions, string switch
cases that are numbers, booleans, `.length` or boolean/number methods, switch
on a number with a string case, switch on a string with a number/boolean case,
conditional switch expressions, mixed-type equality/concatenation,
`match`/`search`/`toLocaleUpperCase`/`toLocaleLowerCase`,
invalid/non-string normalization forms, extra arguments to `normalize`,
`trimLeft`/`trimRight` with arguments, `at`/`codePointAt`/`substr`
with extra arguments, `at` with a non-constant index or out-of-bounds/non-ASCII
index, extra arguments to `startsWith`/`endsWith`/`includes`/
`indexOf`/`lastIndexOf`, non-constant position arguments, non-string arguments
  to `concat`, non-ASCII `concat`, string variables assigned in loops, `new Error`
  with a non-string expression, string array parameters/returns/assignment in
  loops/element assignment in loops/non-string element assignment/copy/dynamic
  indexing, `split` with more than 2
  arguments, non-string separator, non-constant/negative/too-large limit or
  non-ASCII input, split result indexing with a non-constant or out-of-bounds
  index, strings in contracts,
objects, arrays beyond the fixed-size numeric/string local-array subset,
general asynchronous iterators, I/O and other JavaScript features.
The verified subset treats `number` as a mathematical number in linear
rational arithmetic. It does not model IEEE-754
rounding, `NaN` or JavaScript coercion.

## How a proof is checked

The `tsrs_proof` crate has a small kernel:

* formulas are propositional formulas over linear arithmetic atoms;
* formula constructors simplify `True`/`False`, idempotent `And`/`Or`,
  double negation, and implication/iff constants before proof search;
* proof terms use natural-deduction rules (`And`, `Or`, `Not`, implication,
  equality, `False` elimination, case analysis and `Cut`);
* linear arithmetic goals are proved by Farkas certificates: the kernel
  checks that a non-negative linear combination of the hypotheses and the
  negated goal derives a contradiction;
* `check` is the trusted checker; `prove` is an untrusted search that returns
  a proof term, and `prove_checked` checks it.

Verification conditions are generated by symbolic execution.  Each path
carries a list of assumptions. An `if` follows a known constant condition
directly and splits paths for a symbolic condition. A `while` checks the invariant
at entry and after the body, havocs assigned variables after the loop, and
checks the measure for `@total`.  Calls to verified or trusted functions
produce `requires` obligations and assume `ensures`; calls to unverified
functions are allowed in gradual mode with a warning and no assumed facts.

The verifier treats `await` as identity on the underlying value, including
plain values and synchronous call results. An awaited call checks the
callee's preconditions and uses its postconditions on the resolved value.
`@total`, `@never_panics`, `@trusted`, `@verified` and mode selection follow
the synchronous rules. The model has no pending Promises, scheduling,
concurrent mutation, external I/O or separate Promise rejection paths.
In particular, `@total` says nothing about an external operation settling.

Both `for-of` and `for await` over a variable expand per path from a snapshot
of its concrete array or string. An explicit `await` on an entire literal
uses a temporary local so the emitter can await it once, even if it is
empty. Other literal loops evaluate array elements
before the first iteration, then unroll, so even an immediate `break`
preserves precondition checks on later elements. Both forms use the same
generated flags for `break` and `continue`. A `for await` header does not
replace a direct `await` on an async call in an array literal.

## Core pipeline

Functions in a smaller straight-line/`if` subset are lowered to a core
expression language (`CoreExpr`), compiled to a stack-machine bytecode, and
checked by translation validation:

1. symbolically execute the source expression and the compiled bytecode;
2. match paths by their path conditions;
3. for each path, prove with the kernel that the source and bytecode values
   are equal.

The core subset supports integers, booleans, linear arithmetic, comparisons,
boolean operations, `if` and `let`.  It does not support loops, calls,
assignment, division, nonlinear multiplication or `await`.  The translation-validation
report appears as `core <function>: verified=true ...` in the CLI output.

## Runtime checks

`--proof-emit-js` emits JavaScript that enforces the contracts at the
boundary:

* `@requires` is checked at function entry;
* `@ensures` is checked at every `return`, with `result` bound to the returned
  value and `old(x)` bound to the parameter's entry value;
* `@invariant` is checked at loop entry and after every iteration;
* `@decreases` is checked after every iteration;
* `@assert` is checked at the statement;
* division uses a `__div` helper that throws on a zero divisor;
* `@assume` is emitted as a comment (it is a trusted assumption);
* `@trusted` functions still get runtime checks for their contracts.

The emitter preserves `async function`, parenthesized `await` expressions
and `for await` over variables. Loops over plain literals use the unrolled form.
Throwing a contract error inside an async function rejects its Promise.

This is the runtime half of gradual verification: a function whose proof
succeeds is checked statically, and the emitted JavaScript still checks its
contracts at the boundary.  The runtime checks are not proved correct; they
are a separate enforcement mechanism.

## Trusted base and limitations

The proof is about the IR produced by the front end.  The trusted base is:

* the TypeScript parser and the lowering in `crates/tsrs_proof/src/lower.rs`;
* the annotation parser and the formula parser;
* the symbolic-execution engine and its path enumeration;
* the proof kernel and the linear-arithmetic model;
* the core compiler and the symbolic bytecode interpreter used for translation
  validation.

The emitted JavaScript, its runtime checks, the JavaScript engine, the
operating system and the hardware are outside this prototype.  In particular,
this is not an end-to-end proof to x86 machine code; the core pipeline ends at
the bytecode VM.  Extending it to a verified native backend and a machine
model is future work.

## Examples

The following caller proves the precondition of each awaited call and
uses the returned value in a loop.

```ts
// @requires x >= 0
// @ensures result == x + 1
// @total
async function increment(x: number): Promise<number> {
  return x + 1;
}

// @ensures result == 5
// @total
async function sum(): Promise<number> {
  let values = [1, 2];
  let total = 0;
  for await (const x of values) {
    total += await increment(x);
  }
  return total;
}
```

The integration fixtures under `crates/tsrs_proof/tests/fixtures/` cover:

* `basic.ts`: contracts, `if`, `while`, classic `for` and `do` loops with
  invariants and measures, `break`/`continue`, `@total`, `@never_panics`,
  `@assert`, `old(x)`, `switch`, `?:`, `throw`, `try`/`catch`/`finally`,
  `Math.abs`/`Math.min`/`Math.max`/`Math.floor`/`Math.ceil`/`Math.round`/
  `Math.sign`/`Math.trunc`/`Math.sqrt`/`Math.cbrt`/`Math.exp`/`Math.sin`/
  `Math.cos`/`Math.log`/`Math.log2`/`Math.log10`/`Math.log1p`, fixed-size
  numeric arrays, `Math.atan`/`Math.asin`/`Math.acos`/`Math.atan2`/
  `Math.hypot`, `Math.PI`/`Math.E`/`Math.SQRT2`/`Math.SQRT1_2`/`Math.LN2`/
  `Math.LN10`/`Math.LOG2E`/`Math.LOG10E`, `for-of` over array literals,
  local string variables, string equality, string concatenation and string
  indexing, string methods, boolean results and core translation validation;
  also used to exercise `--proof-emit-js`;
* `strict.ts`: gradual versus strict mode;
* `trusted.ts`: a trusted contract used as an axiom by a verified caller;
* `bad.ts`: a failing postcondition;
* `unsupported.ts`: a rejected `for` loop;
* `forof.ts`: `for-of` over local `number[]`, `string[]` and string
  variables, string literals, nested loops, `break`/`continue`/`return`,
  `try`/`finally`, `switch`, `@assert`/`@assume`, and snapshot semantics for
  reassigned iterables;
* `async.ts`: both async return spellings, awaited contracts, arithmetic,
  boolean and string expressions, `Math`, arrays, switch cases, conditional
  expressions, throws, and nested `for await` loops with control flow,
  `try`/`finally`, assertions and reassigned iterables.

Run the tests with:

```sh
cargo test -p tsrs_proof
```
