# Gradual verification and proof-carrying compilation

`tsrs --proof` is an experimental verification mode for a small TypeScript
subset.  It is inspired by Rattle's combination of contracts, proof
obligations, a small trusted kernel and a verified backend, but it is a first
vertical slice: it verifies the subset's IR and a tiny bytecode backend,
generates instrumented TypeScript with runtime contract checks, and emits
JavaScript through the normal `tsrs` emitter.  The normal `tsrs` checker
validates both the input and the instrumented TypeScript.  It does not verify
the TypeScript compiler, the emitted JavaScript, or a JavaScript engine.

It is not part of TypeScript conformance and is not a production verification
tool.

## Find the right check

- [Proof Quality and CI](proof/quality.md) explains conditional coverage, axiom drift, Contract Strength,
  inference, [nested loop equivalence](proof/quality.md#loop-equivalence), [heap graphs and live Proxy handlers](proof/quality.md#heap-identity-and-proxy),
  [finite and recurring Promise schedules](proof/quality.md#promise-interleavings) and automation. See the [report reference](proof/quality.md#report-reference).
- [Git refactor checks](proof/quality.md#checking-refactors-against-git) compare changed standalone TypeScript functions against a revision.
- [Project verification](#project-verification-and-proof-coverage) covers linking, incremental checks and budgets.
- [Workspace proofs in Node](proof/workspace.md) explains the `tsrs/proof` API, reviewed local rules, integration checks and runtime comparisons.
- [Executable counterexamples](#executable-counterexamples) and [independent checks](#independent-checks-and-mutation-campaigns)
  cover reproduction, certificates and differential testing.
- Run `tsrs --proof --proof-help` to see the flags supported by your build.

## Extended subset

[The executable examples](../crates/tsrs_proof/tests/fixtures/extensions.ts) exercise the following
cases. Run `tsrs --proof --proof-mode strict crates/tsrs_proof/tests/fixtures/extensions.ts`
from the repository root.

| Area | Supported behavior | Boundary |
| --- | --- | --- |
| Local objects (default) | A fresh record or class instance owns scalar fields. A direct alias shares the fields. Reads, writes with `=` and identity tests on local names observe that sharing. | The lowering uses fresh field bindings. A record that is aliased cannot also be rebound. No escaping references, nested heap, prototypes or general dynamic aliasing. |
| Classes and interfaces | Private classes with literal field initializers or an empty constructor with required scalar parameter properties. Local records can use a same-file interface with a matching scalar shape, including explicit scalar type arguments. | No methods, subclassing, getters, merged interface model or polymorphic dispatch. Class instances are flattened in the emitted code. |
| Types | Scalar-constrained function type parameters, same-kind literal unions including named aliases, and private numeric or string enum types and member reads. | Types are erased to their scalar representation. The proof does not infer a disjunction from union types. No mixed representations or general generic instantiation. |
| Labels | Loop and switch labels, including jumps across nested `while`, `do` and classic `for` loops. | No labeled blocks or jumps across an intervening `switch`, `for-in` or `for-of` target. |
| Iteration and promises | Finite generators, local iterator handles, direct async steps, scalar Promise outcomes and selected combinators. See [protocol objects](#local-heap-and-protocol-objects). | [Static scheduling](#static-scheduling-and-unknown-thenables) covers local jobs, explicit queues, recurring event invariants and unknown await outcomes. Use [runtime checks](#runtime-checks-for-native-protocols) for arbitrary native implementations. |
| Exceptions (default) | Numeric `@signals` clauses, exceptional call paths, scalar throws and flat object literal throws with scalar fields. A catch can read a field such as `e.code`. | For object identity, arbitrary thrown values and nested handlers, see [exceptional exits in `@collections`](#recursive-traps-and-exceptional-exits). |
| Strings | Equality and inequality on variables and unescaped quoted literals, plus UTF-16 `.length` in contracts. | Unknown string equalities become propositional atoms. No general string solver or automatic inference of length from equality. |
| Products (kernel) | Checked polynomial expansion cancels matching terms and proves nonnegativity of sums of even monomials. | Degree at most 16, at most 256 terms, and a 4096-step expansion budget. Remaining nonlinear comparisons fail verification. |
| Floating point (kernel) | Closed numeric expressions in `Object.is`, `Number.isNaN`, `Number.isFinite`, `Number.isInteger` and selected `Number(...)` conversions. | Only safe integer conversion results other than negative zero enter the integer IR. Symbolic arithmetic still uses mathematical numbers. |

These reductions are trusted steps before kernel checking. A certificate checks the resulting
obligations. It does not certify the reductions themselves or the equivalence of the emitted
JavaScript with all observable behavior of the input.

### Symbolic collection inputs and unbounded quantifiers

Use `@collections` with the [Z3 setup](#optional-z3-arithmetic) and an
`@ensures` clause on a synchronous function. Run the
[collection examples](../crates/tsrs_proof/tests/fixtures/collections.ts) with

```sh
target/debug/tsrs --proof --proof-mode strict crates/tsrs_proof/tests/fixtures/collections.ts
```

```ts
// @collections
// @ensures m.has(k) && sameValue(m.get(k), v)
// @ensures m !== b || sameValue(b.get(k), v)
// @ensures forallValue(t, sameValueZero(t,k) || sameValue(m.get(t), old(m.get(t))))
export function put<K,V>(m: Map<K,V>, b: Map<K,V>, k: K, v: V): void {
  m.set(k, v);
}

// @collections
// @requires isIndex(i)
// @ensures sameValue(a[i], v) && (i in a)
// @ensures forall(j, j === asIndex(i) || sameValue(a[j], old(a[j])))
export function write<T>(a: T[], i: number, v: T): void {
  a[i] = v;
}
```

The solver receives universal and existential quantifiers directly. There is
no enumeration bound on input size or binder ranges. JS array length still
has its native maximum of 4294967295. The symbolic mode uses TypeScript
expression syntax in contracts. Use `!p || q` for implication and strict
equality for JS comparisons. A binder cannot shadow a visible name. The range form
`forall(i, 0, a.length, P)` or `exists(i, lo, hi, P)` uses a symbolic
half-open integer range without the kernel expansion limit.

| Expression | Meaning |
| --- | --- |
| `forall(i, P)`, `exists(i, P)` | All mathematical integers, including negative values. Integer operations with a bound index and integer literals or array lengths stay exact. `asNumber(i)` converts to binary64. |
| `forallValue(k, P)`, `existsValue(k, P)` | The JS value domain, including references. Guard a property of the members of a set with `!s.has(k) || P`. |
| `old(expr)` | Evaluate using the entry heap and original parameters, retaining quantifier bindings. |
| `isIndex(i)` | A binary64 number representing a valid array index. `asIndex(i)` checks this and returns the exact mathematical index. Normal code must prove this for dynamic array access. Mathematical lookup outside the array returns undefined. |
| `isNumber`, `isBoolean`, `isString`, `isObject` | Tests on tagged values. `isObject` matches references. Use `isArray`, `isMap` and `isSet` for nested collection reads. |
| `sameValue(x,y)`, `sameValueZero(x,y)` | Object.is semantics and collection key equality, respectively. Both identify NaNs. Only the latter identifies both signed zeros. |

Every parameter may share identity with other compatible references. All
writes update the same heap. Array holes are distinct from present undefined
values. Indexed writes can extend an array with holes. Map membership is
independent of the stored value. Numeric arithmetic uses binary64, including
rounding, infinities and NaN. Pure conditions must produce booleans. JS loose
equality is limited to nullish checks and the numeric index fragment.
The model assumes ordinary mutable builtins without proxies, overrides,
indexed prototype properties or resource exhaustion. By default, input records have ordinary data fields and Object.prototype. See [external prototype graphs](#external-prototype-graphs) for open inputs.

Supported operations include array index access, `in`, delete, length,
single-item push, pop, includes, some, every and map. Expression callbacks
must be synchronous and pure. Map supports get, set, has, delete, clear and
size. Set supports add, has, delete, clear and size. Local array literals,
empty Map/Set constructors, aliases, conditionals, `@assert` and returns
are supported. A pure for-of search may return a constant boolean under
a single if, including for `[key, value]` pairs. A while loop requires
`@invariant`. Verification checks initialization and preservation over
arbitrary loop heads and partial correctness on exit. Restate any needed
heap facts in the invariant.

The abstraction allows extra states. In particular it does not reconstruct
a complete enumeration from a symbolic size or infer element types from
generic arguments. An unproved condition can therefore reflect missing
invariants or a spurious counterexample. References in cells can be stored,
returned and compared. Access through a nested collection reference requires
proof of its kind, for example `@requires isMap(rows[0])`. See [shared records and effects](#shared-records-callbacks-and-calls) for supported mutations and iteration.
Arbitrary iterable implementations remain outside this mode. Unsupported expressions,
timeouts and unknown results fail verification. Unrestricted quantified
formulas have no complete decision procedure.

This mode trusts the translation and Z3. It does not issue kernel
certificates, export Lean goals or synthesize runtime checks. Compile the
original TypeScript normally to preserve native collection behavior.

### Shared records, callbacks and calls

[The effects examples](../crates/tsrs_proof/tests/fixtures/effects.ts) use
`@collections` with ordinary mutable data records. Inline object types and
same-file interface parameters are assumed to describe plain records.
Their identity is an address in the same symbolic heap as the collections.
Fields may refer to other records, collections, or the record itself.
There is no input graph size or depth bound. A nested dereference must be
justified, for example by `isRecord(root.next)` or equality to a record
parameter. Reads of missing fields return undefined. Named data properties
support assignment and delete. Use `@requires isDataKey(name)` for a
symbol or a computed string key that cannot name an inherited Object property.
Local objects can also use [prototype lookup](#live-handlers-accessors-and-prototypes). Reachability facts still require explicit justification.

A direct call to another `@collections` function in the same file checks its
preconditions at the call site. The callee receives its own parameter
bindings and entry snapshot for `old(...)`. Use a statement, initializer,
assignment or return for these calls. Arguments must be pure.

[Recursive effects](../crates/tsrs_proof/tests/fixtures/inductive-effects.ts)
use `@decreases`, for example `@decreases items.length`. Give each recursive
function a nonnegative integer measure and describe the returned value and
heap in `@ensures`. The checker proves strict descent between measured calls
and checks every reachable measured body independently, including mutual
recursion. A call replaces the mutable stores with fresh stores constrained
by the postconditions. State explicitly which fields remain unchanged.
This induction has no call depth bound. Parameters must keep their bindings.
Unmeasured bodies are inlined up to eight functions. JavaScript stack
exhaustion and other resource failures are outside the proof.

[Live iteration](../crates/tsrs_proof/tests/fixtures/live-iteration.ts)
uses `@invariant` on a synchronous `forEach` arrow or a `for...of` loop.
The checker proves initialization and preservation for each continuing path.
A callback return advances the iterator. Loops also support unlabelled
`break` and `continue`. For arrays, use `cursor` for the mathematical index
and `initialLength` for the length at entry. Array `forEach` snapshots
the length and skips holes. Array `for...of` reads the current length
and yields undefined for holes. Both observe writes through aliases,
including changes to `length`.

```ts
// @collections
// @ensures a.length === old(a.length)
// @ensures forall(j, 0, a.length, !(j in a) || sameValue(a[j], x))
export function overwrite<T>(a: T[], x: T): void {
  // @invariant a.length === initialLength
  // @invariant forall(j, 0, cursor, !(j in a) || sameValue(a[j], x))
  a.forEach((v, i, alias) => { alias[i] = x; });
}
```

For Map and Set, `before(m, a, b)` requires both keys to be present and
the first to precede the second in insertion order. Updating an existing
key preserves its position. Delete followed by insertion moves it to the
end. A for-of body that immediately returns a pure expression uses the
first live entry. Map iteration accepts `[key, value]`. In a Map or Set
invariant, `visited(k)` means the key is currently present at or before
the iterator cursor. New entries can be visited later, even after a
clear. Repeated reinsertion can prevent termination. The proof covers
normal completion and does not guarantee termination. Nested mutating
`for...of` and `forEach` traversals need an invariant on each loop.
The innermost array traversal supplies `cursor` and `initialLength`.
`visited` belongs to the current Map or Set traversal. Returning from a
callback advances that callback's iterator, including from an inner
`for...of`. All levels share the heap. Each inner induction forgets
mutable state, so include facts needed by the outer proof in the inner
invariant.

[Symbolic Proxy examples](../crates/tsrs_proof/tests/fixtures/proxy-symbolic.ts)
exercise all 13 trap names. A local `new Proxy(target, handler)` has its
own identity. Aliases share the handler and the target's live heap.
Use synchronous methods or arrows. Plain input targets must be extensible
objects with configurable, writable data fields.
Use a function expression target for `apply` and `construct` only.
Direct property operations, calls, construction and selected `Reflect`
signatures execute the corresponding traps. Missing get, set, has and
deleteProperty traps forward to ordinary records.

The proof checks trap invariants, including unique string or symbol keys
for `ownKeys`, object results for construction and truthful extensibility
reports. Use dense argument arrays and complete data
descriptors. Non-extensible targets remain outside the model.

[Revocation, symbols and re-entry](../crates/tsrs_proof/tests/fixtures/reentrant.ts)
have executable examples and strict proofs.

* `Proxy.revocable` supports a local handle or destructured proxy and
  revoker, including renamed bindings. Revocation is idempotent and all
  aliases observe it. Use `isRevoked(p)` in a specification. Revoked dispatch
  raises a TypeError that can be caught or covered by an exceptional contract.
* `symbol` parameters may alias. `Symbol()` and `Symbol(description)`
  allocate distinct identities. `Symbol.for(key)` shares identity by
  string key. Well-known symbols such as `Symbol.iterator` have their own
  identities. Use `isSymbol(k)` or `isDataKey(k)` in contracts. Descriptions
  and registry arguments must be strings. The model does not coerce objects.
* An unannotated handler can re-enter once per active trap. The solver
  must prove a further entry unreachable. For data-dependent recursion,
  use the induction rule below.

#### Live handlers, accessors and prototypes

[Examples with shared handlers and prototypes](../crates/tsrs_proof/tests/fixtures/proxy-live.ts)
run under Node.js and the strict checker. Use a local literal with methods
or a `ProxyHandler<T>` binding. The handler is a separate object. Assigning
an arrow or function expression through an alias, or deleting a method,
affects subsequent operations on every proxy sharing that handler.
A running trap keeps the method already selected. Methods can update the
handler through `this`. A getter can supply a trap at dispatch time.

```ts
// @collections
// @ensures result === swap
export function selectHandler(box: { value: unknown }, swap: boolean): boolean {
  const h: ProxyHandler<typeof box> = { has() { return false; } };
  const proxy = new Proxy(box, h);
  if (swap) h.has = () => true;
  return "value" in proxy;
}
```

Use literal getters and setters or define named accessors with
`Object.defineProperty` and `Reflect.defineProperty`. An inherited
accessor runs with the original receiver as `this`. A missing setter
makes `Reflect.set` return false and a strict assignment throw. The
`in` operator does not invoke a getter. Reads with symbolic data keys
split on each possible named accessor.

New accessor descriptors default to non-configurable. The checker
tracks enumerability and getter/setter identities. A protected accessor
cannot be deleted or replaced. Reflect reports false for an incompatible
change. Strict delete and Object.defineProperty raise TypeError. Proxy
traps must respect the target's protected properties after execution,
including membership, deletion, missing getters or setters, descriptor
compatibility and inclusion in `ownKeys`. Use literal descriptor flags
and supported inline methods. Arbitrary computed descriptors and custom
receiver descriptor traps on writes remain outside the model.

Build local chains with `Object.create` or literal `__proto__`. Rewire
them with `Object.setPrototypeOf` or `Reflect.setPrototypeOf`. The checker
walks ordinary objects, empty forwarding proxies and direct synchronous
`Reflect.get`, `Reflect.set` and `Reflect.has` forwarders iteratively.
There is no fixed prototype depth cutoff. An effect-free forwarding
cycle must be unreachable. Other handlers still use the call and
induction rules below. Symbolic execution budgets and solver limits apply.

#### External prototype graphs

[Prototype examples](../crates/tsrs_proof/tests/fixtures/prototype-graphs.ts)
use a separate `@requires isPrototypeNode(x)` for each `object` or
`unknown` input with an open prototype chain. The contract assumes
ordinary extensible objects with writable, configurable data properties
and no hidden Proxy or accessor code, except for the standard terminal
Object.prototype. Chains can end at
null or Object.prototype and can share ancestors. The model imposes no
input size or depth bound. Use `prototypeOf(x)` in contracts,
`Object.getPrototypeOf` or `Reflect.getPrototypeOf` in code, and
`Object.hasOwn` to distinguish a hole from an own undefined value.

```ts
// @collections
// @requires isPrototypeNode(child)
// @requires isPrototypeNode(parent)
// @requires prototypeOf(child) === parent
// @requires !Object.hasOwn(child, "value")
// @ensures sameValue(result, parent.value)
export function inherited(child: object, parent: object): unknown {
  return Reflect.get(child, "value");
}
```

The solver models a parent function on object identities. Heights
decrease on observed links. Each lookup expands the own-property rule
at visible nodes in the current heap. A symbolic lookup represents the
remaining suffix. Bind intermediate nodes when a proof depends on
their contents.

[Open effects](../crates/tsrs_proof/tests/fixtures/open-effects.ts)
use `@requires isMutablePrototypeNode(x)` for a rewritable ordinary node.
A proposed parent may be another input, Object.prototype or null.
`onPrototypeChain(p, x)` includes p itself and is false for null.
A cycle makes `Reflect.setPrototypeOf` return false and
`Object.setPrototypeOf` throw TypeError. Both leave the graph unchanged.
Successful writes update a shared table by identity. The entry table
remains available to `old(prototypeOf(x))`. Reachability beyond visible
nodes stays symbolic, so a proof may need an explicit non-cycle premise.

Use separate input clauses `@requires isExternalHandler(h)` for an
unknown Proxy handler, `@requires isExternalObject(o)` for effectful
property access, or `@requires isExternalAccessor(read)` for a function
installed as a getter or setter by Object.defineProperty. These inputs
model synchronous calls. The checker considers both a normal completion
and an arbitrary thrown JS value, including effects before the throw.
An unknown trap includes the lookup of the handler method and possible
forwarding. By default a call forgets heap contents, sizes, insertion
order, mutable captures, prototype links and tracked descriptor layouts.
Reference identities remain intact. Later operations needing a lost
layout can fail to verify. External code must preserve the declared
representation of modeled inputs and standard builtins.

[External contracts](../crates/tsrs_proof/tests/fixtures/shared-closures.ts)
are trusted standalone `@requires` premises on the verified function.
They apply to every invocation of that operation through the specified
input and its direct aliases, across keys and receivers. Include all
effects of lookup, forwarding, callbacks and reentry. A contract on a
getter that retrieves a trap does not constrain the subsequent trap
call. The checker cannot establish these premises from opaque code or prove its termination.

```ts
// @requires isExternalAccessor(read)
// @requires externalStores(read, "get", t, "x", token)
// @requires externalThrows(read, "get", token)
```

Here the getter writes the entry value of `token` to `t.x` before throwing
that same value. The write is visible through every alias in `catch`.
Choose at most one write clause and one completion clause per input and
operation. Omitting either leaves that aspect unrestricted.

| Clause | Assumed effect |
| --- | --- |
| `externalReadsOnly(h, "get")` | All tracked state is preserved. |
| `externalWrites(h, "set", a, "x", b, "y")` | Only the listed ordinary record fields may change or disappear. Supply one or more record and literal field pairs. |
| `externalStores(h, "get", a, "x", v)` | Only this field changes and its final value equals the entry value of `v`. |
| `externalNoThrow(h, "set")` | Normal completion with an unspecified valid result. |
| `externalReturns(h, "get", v)` | Normal completion with the entry value of `v` for get or apply. |
| `externalThrows(h, "get", e)` | Exceptional completion with the entry value of `e`. |

#### Checking callback implementations

When source is available, pass a named synchronous `@collections` function
as a handler method or as a getter or setter in a descriptor. In project
mode, a named import can refer to an implementation in another input
file, including through an alias or re-export. The checker uses the
resolved declaration and its own module for annotations. A parameter
with the same spelling remains an input. An imported callback must be
available to the project checker. Nested imports from within the
callback and cross-module recursive helper summaries are unsupported.

```ts
// @collections
// @ensures externalStores(t, "x", t)
// @ensures result === t
export function read(t: { x: unknown, y: unknown }): object {
  t.x = t;
  return t;
}

// @collections
// @ensures result && sameValue(t.y, old(t.y))
export function run(t: { x: unknown, y: unknown }): boolean {
  const p = new Proxy(t, { get: read });
  const value = p.x;
  return value === t && t.x === t;
}
```

In `@ensures` and `@signals`, `externalReadsOnly()`,
`externalWrites(t, "x", other, "y")` and `externalStores(t, "x", v)`
are obligations on the implementation. They compare the final heap
with the entry heap, allowing only the declared record fields to differ.
`externalStores` also requires the specified entry value in the final
field. Aliases see the same slot. Sizes, insertion order, prototype
links, descriptor layouts and pre-existing captured cells must match.
This checks net effects at each exit. Temporary writes restored before
exit can pass, and even private allocations can prevent a proof.
Use ordinary predicates on `result` or `exception` for the completion
value. At a call the checker executes the body symbolically on the actual
arguments, checks its contract and propagates throws to the caller.
The same exit checks apply to annotated local accessors and traps.

#### Recursive traps and exceptional exits

[Induction examples](../crates/tsrs_proof/tests/fixtures/proxy-induction.ts)
cover all 13 internal methods on revocable proxies. Annotate an inline
method with `@decreases`, `@ensures` and any required `@requires`. The
checker verifies the body for arbitrary arguments of that internal method
and a fresh heap in which the proxy is active. The target, proxy and
captured references keep their identities. The measure must be a
nonnegative integer and decrease strictly on each measured recursive
edge, including mutual calls across different proxy instances. Each
active proof is keyed by proxy identity, trap declaration and the current
method table. There is no
unrolling depth for these proofs. Native stack exhaustion is excluded.

Measured methods can replace or delete traps. Declare a lasting change
with a standalone `@ensures trapIs(this, "get", next.get)` or
`@signals trapIs(this, "has", undefined)`. Here `next` is a stable local
handler and undefined denotes removal of the own method. Every normal
or exceptional exit must prove the corresponding table. Unmentioned
entries retain their method identities. Re-entry with a different
table creates another induction case. Recursive edges use a finite
set of code sites and tracked objects.

A measured method can install multiple fresh functions. Use one
`@ensures freshTrap(this, "set")` per changed slot, or `@signals` for an
exceptional exit. If several assignments target the same slot, select
the one that must be installed on that exit. For example,
`@ensures freshTrap(this, "get", 2)` and
`@signals freshTrap(this, "get", 1)` select different bodies. Number
direct `this.get = ...` arrow and function expressions from one in
source order, including branches and excluding nested functions. Each
evaluation creates a distinct function. Induction compares code sites
and captured locations. Each exit must establish its declared site.

[Shared closure examples](../crates/tsrs_proof/tests/fixtures/shared-closures.ts)
use initialized outer `let` bindings. Traps and accessors share the same
location with the declaring scope. A write remains visible across
normal returns, exceptions and subsequent reassignments. Measured calls
generalize cell values, so specify any required final value in the
postcondition. Summarized closures can capture the target, handler and
outer bindings, including shared cells.

[Escaping frames](../crates/tsrs_proof/tests/fixtures/frame-effects.ts)
allow a fresh trap to retain an initialized local `let`, `const` or a
parameter from a recursive invocation. The location remains live after
the call returns or throws. The induction hypothesis abstracts the
contents of escaped cells. Use a postcondition such as
`trapCapture(this, "get", "cell") === t` to establish a value. A chain
of new functions can retain its predecessors, as in `history`, without
an allocation count or recursion depth in the proof.

By default, closures installed on the same exit share a location for
each captured local name. To distinguish different frames or blocks,
use the optional fourth argument. For example,
`freshTrap(this, "get", 1, 1)` and `freshTrap(this, "set", 1, 2)`
require independent locations for locals with the same name. The
numbers label sharing groups, not stack depths. The checker validates
the pattern in both directions. Outer variables keep their original
locations. Direct assignments to `this.get` and `this["get"]` are
recognized, even for temporary replacements during recursion.

Induction tracks a finite set of construction sites and descriptor layouts.
Changing accessor layouts during induction and merging incompatible
layouts at a call join remain unsupported.

Use stable parameter bindings and the original receiver for measured
get and set traps. An inline method can also capture a local proxy,
revoker or handle declared with `const`. Updates to captured objects
remain visible to all aliases. Measured traps can inline ordinary
same-file `@collections` helpers. For mutual recursion, bind both
proxies with top-level `const` declarations inside the function before
the first call. Each method needs its own contract. Separate recursive
function summaries within measured traps remain unsupported.

[Exception examples](../crates/tsrs_proof/tests/fixtures/proxy-completions.ts)
show nested `try`, `catch (e)`, rethrow and `finally` across traps and
calls. Every exceptional exit carries the thrown JavaScript value and
the heap at the point of failure. A normal `finally` preserves the
pending completion. A throw, return, break or continue inside it replaces
the pending completion.

Use `@signals` with `exception` to describe an escaping value and its
effects. Multiple clauses must all hold. Omitting `@signals` requires
that no exception escapes a verified function or measured trap. For an
always-throwing body, use `@ensures false`. As with function summaries,
state all needed heap facts separately for normal and exceptional exits,
including `isRevoked(p)` when the caller relies on revocation.

Modeled TypeErrors include revoked dispatch, duplicate own keys, invalid
prototype or constructor results, inconsistent extensibility and invalid
configurability claims for complete data descriptors. A handler can
revoke its own proxy and finish normally. Subsequent dispatch observes
the revocation. This is a synchronous model. Unsupported JavaScript
expressions and untracked prototype walks remain outside the
proof, even inside a catch block.

#### Generated functions, handler fields and closure chains

[Executable examples](../crates/tsrs_proof/tests/fixtures/generated-chains.ts)
exercise `Function` and `new Function`. The checker parses the generated
body without executing source text. Every construction allocates a new
function identity, even when code is reused during induction. Generated
functions have no lexical access to the constructor's caller.

```ts
// @collections
// @requires isIdentifierKey(field)
// @ensures sameValue(result, t[field])
export function read(t: { [key: string]: unknown }, field: string): unknown {
  const fn = new Function("t", "return t." + field);
  return fn(t);
}
```

The `return t.` and `throw t.` templates accept an arbitrary symbolic
ASCII identifier from the supported data keys, with an optional trailing
semicolon. `isIdentifierKey` checks the entire interpolated fragment.
For literal concatenation and other fixed fragments, use a premise such
as `@requires functionSource(fragment, "x")`. The proof checks equality
to the witness at construction. Supported statements include return,
throw, strict equality tests and direct parameter field operations.
Generated writes require an explicit `'use strict';` or `"use strict";`
prefix. Parameters must be simple names. The expression subset includes
parentheses, numeric addition, subtraction and multiplication, comparisons
and boolean negation. An empty `Function()` returns a fresh callable whose
result is `undefined`.

[Dynamic call examples](../crates/tsrs_proof/tests/fixtures/dynamic-calls.ts)
also exercise direct, unshadowed `eval` in strict code. A known script can
read visible bindings, assign modeled mutable cells and fields, evaluate
expressions and throw. The last expression supplies the completion value.
Aliases and closures see the writes even when a later statement throws.
For example, `@requires functionSource(source, "cell = other; t.x = cell; cell")`
lets the checker prove that `eval(source)` returns the very object stored in
both locations. A proven non-string argument passes through unchanged.

For arbitrary string inputs use `@requires opaqueCode(source)`. This is a
**trusted assumption** of synchronous return or throw, standard builtins
and preservation of modeled object kinds and representations. The checker
does not inspect the program or establish these assumptions. It allows a
construction exception for `Function` and models calls and direct eval with
unknown results, exceptions and changes to the heap and lexical cells.
Opaque direct eval requires a nonrecursive entry frame. This abstraction
cannot prove the behavior of arbitrary code. Indirect eval, declarations,
embedded calls and general syntax errors are outside the precise fragment.

The 13 Proxy operations have fixed names. An ordinary handler may also
have arbitrarily many data fields. The heap indexes these by object
identity and property key. Use `handlerField(h, k)` and
`hasHandlerField(h, k)` for own auxiliary fields outside quantifiers.
A symbolic write must preserve known trap and accessor slots. A symbolic
callable field can be read, saved and invoked when the proof establishes
the loaded function identity. An earlier write is only a candidate for
this proof. Open ordinary input handlers use `isPrototypeNode` or
`isMutablePrototypeNode` and must establish an absent or nullish trap
for forwarding. Unknown executable handlers still use the external
effects model.

For a structural chain, save the previous method in a local `const` and
assign a wrapper at a `freshTrap` site. A pure forwarding call such as
`this.get = (t, k, r) => previous!(t, k, r)` invokes the seed as a standalone
call. For effectful chains, give the seed a contract. A wrapper with the
same parameter names can inherit it. To specify a different contract,
place annotations between the assignment and the arrow parameters.

```ts
const previous = this.get;
this.get =
  // @requires isString(label)
  // @ensures result === obj
  (obj, label, receiver) => {
    const value = previous!(obj, "inside", obj);
    return obj;
  };
```

The checker proves the seed and repeated step on arbitrary stores. It
evaluates transformed arguments in order, checks each possible callee's
preconditions and uses its own `@ensures` and `@signals` for the two exits.
The structural proof has no fixed chain length.

For a cycle, capture a mutable `let` link and reassign it to
`this.<slot>` after installing the wrapper. Establish the final identity
in the installer, for example with
`@ensures trapCapture(this, "get", "previous") === this.get`.
The checker follows the links through a finite set of known methods back
to the starting method. Every edge must preserve the captured identity
and strictly decrease a nonnegative integer `@decreases` measure relative
to the caller's entry. See `cyclic` and `mutual` in the dynamic call examples.

These proofs require a single predecessor per wrapper, compatible arity
and argument domains, and stable descriptor layouts. Structural induction
uses one repeated wrapper body. Nested independent inductions, arbitrary
rewiring during traversal and native stack exhaustion are outside the model.

### Typed local data and finite specialization

[Finite examples](../crates/tsrs_proof/tests/fixtures/finite.ts) use `@finite` on
synchronous functions with zero to eight boolean inputs. The checker enumerates
every input combination, with a shared budget of 100,000 evaluation steps.
It emits a decision tree in the verification IR with boolean, string or safe
integer results. Put contracts on the function. Unsupported operations on an
evaluated path and budget exhaustion stop verification.

The typed evaluator stores references to local allocations. A write resolves
its location before evaluating the right-hand side. Re-reading a narrowed field
sees writes through aliases, including changes to a union discriminant. Missing
record fields read as `undefined`. Optional field reads, `??`, strict comparisons,
loose nullish checks and tag switches are supported. The symbolic `@heap` path
also distinguishes null and undefined [in optional links](../crates/tsrs_proof/tests/fixtures/narrow.ts).

Dense sequences support push, pop, includes, map, filter, some, every, find,
findIndex, forEach and reduce with an initial value. Synchronous expression
and block arrows may update captured bindings and shared objects. Traversal
fixes the initial length and reads later elements live. Removed elements
are skipped by forEach, reduce, some, every and filter. Find and findIndex
visit missing indices as undefined. Sparse map output is rejected. Local
Map and Set support mutation, lookup, size, spread, for-of and live forEach
in insertion order. SameValueZero equates NaN keys and both zeros.
Distinct objects remain distinct keys.

[Finite effects](../crates/tsrs_proof/tests/fixtures/finite-effects.ts)
include local `new Proxy(record, handler)` with a distinct identity and
inline synchronous get/set methods or arrows. Traps capture lexical bindings,
receive the original target, string key and receiver, and can update state.
Omitted traps forward to the target. Reflect.get and Reflect.set support
plain records and forwarding to the corresponding receiver. A false set
result, unsupported traps or more than 12 nested trap calls stop verification.
For revocation, reflective enumeration and additional traps, see the
[symbolic subset](#shared-records-callbacks-and-calls) or use native runtime checks.

The specialization step is trusted. The kernel checks the resulting tree
under the declared parameter types. This assumes standard builtins and plain
data, excludes proxies and prototype changes, and does not establish a general
theorem about arbitrary collections supplied by callers.

### Predicates, ghost state and bounded quantifiers

```ts
// @predicate between(v, lo, hi) = lo <= v && v <= hi
// @requires between(x, 0, 10)
// @ensures exists(j, 0, 5, result == old(x) + j)
export function snapshot(x: number): number {
  // @ghost let start = x
  x = x + 3;
  // @assert x == start + 3
  return x;
}
```

Predicates are closed, nonrecursive formulas local to one function. Use every
formal parameter. Numeric ghost bindings are block scoped and can be updated
with `// @ghost start = start + 3` before a statement. Plain TypeScript treats
these annotations as comments. Instrumented checks can use generated locals.
See [specs.ts](../crates/tsrs_proof/tests/fixtures/specs.ts) for indexed reads.

`forall(i, 0, 3, xs[i] == i + 1)` expands to a conjunction over 0, 1 and 2.
`exists` uses disjunction. Bounds are nonnegative integer literals, the upper
bound is exclusive and the range has at most 256 elements. Empty ranges
give true for forall and false for exists. Expansion has a nesting limit
of 16 and a token budget of 8192. Normal solver and certificate limits apply.

### Effect contracts and proof diagnostics

The [proof quality examples](../crates/tsrs_proof/tests/fixtures/proof-quality.ts)
combine record permissions, counter inference and scheduled reactions. Set
`TSRS_PROOF_Z3` as described under [optional Z3 arithmetic](#optional-z3-arithmetic).

```ts
interface Cell { value: unknown; owner: unknown }

// @collections
// @requires a === alias
// @invariant a.owner === a
// @reads a.value
// @modifies a.value
// @preserves a.owner
// @ensures result === a && a.value === a
export function store(a: Cell, alias: Cell): unknown {
  alias.value = a;
  return alias.value;
}
```

| Annotation on a top-level `@collections` function | Checked property |
| --- | --- |
| `@pure` | No modeled writes to record or collection storage, even if a later write restores the value. Incompatible with `@modifies`. |
| `@reads a.x, b.y` | Executable reads must be within these locations. Specification reads are exempt. |
| `@modifies a.x, b.y` | Every write or deletion must target an allowed location. |
| `@preserves a.x` | The entry cell must match the final cell, including presence, reference identity, NaN and signed zero. This permits temporary changes. |
| `@invariant a.owner === a` | Require the condition at entry and prove it on normal and declared exceptional exits. Loop invariants retain their existing meaning. |

Locations use the entry object's identity. In the
[graph examples](../crates/tsrs_proof/tests/fixtures/graph-effects.ts),
`@modifies root.next.payload` follows a proved record link at entry.
An indexed location such as `a[i]` or `r[k]` freezes the index or property
key, including a symbol. An alias must be proved equal on the current path.
Grant the whole object to allow all its own locations, for example
`@reads m, s` and `@modifies m, s` for a Map and a Set. This permission
does not extend transitively to objects stored inside. Array growth, length
changes, push/pop and collection method mutations need whole-object write
permission. A pop also reads its element. Read lists constrain explicit
reads, not the implementation's internal bookkeeping.

Inline same-file helpers must meet the caller's permissions as well as
their own. Omitting a list leaves that direction unrestricted. The frame
subset rejects recursive summaries, constructors, callbacks, loops, explicit
throws, Proxy traps and unrecognized indirect effects. Whole-collection
preservation compares modeled stores, sizes and insertion stamps. This
conservative check can reject a sequence that restores observable contents
but changes internal order metadata. A function boundary invariant alone
does not impose frame restrictions.

A failed SMT obligation can include a **partial model**. Repeated
`object#3` labels identify the same object within that model. The projection
includes parameters, up to 16 directly named fields per input record, sizes
and the first four array slots, with at most 64 values overall. Missing cells
are distinct from `undefined`. A model can describe an abstract loop head or
an unconstrained effect. It need not be a reproducible TypeScript input.
Model retrieval is best effort and cannot turn a failed proof into a success.

For a failing collection proof, set `$env:TSRS_PROOF_HEAP = "full"`
in PowerShell to request the underlying SMT model, including input cells,
sizes, prototype links, insertion order, auxiliary interpretations and
normal exit stores with path guards. The output retains array default
values and store expressions, even for cells outside the small projection.
Remove the environment variable to return to the compact report. The Z3
timeout and output budget still apply. Model identities are local to a
single counterexample. An open symbolic heap can have infinitely many
entries and need not correspond to a concrete JS program state.

In strict mode inconsistent entry premises detected by the kernel or Z3
fail verification. The kernel also warns on an assertion path it can prove
unreachable. The solver checks entry feasibility separately from the body
when there are preconditions. An unknown feasibility result produces a
warning. An unknown result for a proof obligation never counts as a proof.

### Checked inference

In `@nonlinear` and `@ieee754` functions without an explicit postcondition,
the checker can [derive a relation](../crates/tsrs_proof/tests/fixtures/inference-relations.ts)
directly from the scalar body. It substitutes local bindings and assignments,
accumulates branch guards, and combines returning paths in terms of `old(...)`
and `result`. For example, the real model can recover
`result == ((old(x) + ((old(y) * 3) - 7)) * 2)` after a local computation
and a reassignment of `x`. No predefined comparison is needed. The binary64
relation accounts for NaN and distinguishes signed zeros using reciprocals.
The checker reparses the suggested formula as a contract and asks Z3 for a
violating return before reporting it.

This projection covers straight-line and branching scalar expressions.
Nested numeric conditionals inside arithmetic create guarded alternatives,
including the Cartesian product when both operands branch. For example,
`(a ? (b ? x : 2) : 3) * (b ? 5 : 6)` retains both guards in its relation.
Loops, heap mutation and recursion need separate reasoning. Projection
stops at 64 paths, 8192 bytes of formula text or 32 levels of parentheses.
The checker also tries weaker comparisons with zero, Boolean constants
and same-typed entry parameters, such as `result >= old(a)` for a maximum.
Each suggestion requires a reachable return and a successful validity check.
Unreachable scalar assertions produce a warning. Supply `@ensures` when no
candidate succeeds.

For ordered scalar loop guards the checker freezes modified endpoints
at loop entry. It tries a nondecreasing lower endpoint or nonincreasing
upper endpoint, and the difference between the upper and lower endpoints
as an integer-step or binary64 rank for `@total`. Initiation, preservation
and progress are all obligations. An unsuccessful heuristic may need a
different explicit annotation. Successful inferences appear in the report's
warnings. They never modify source or become trusted premises.
The real polynomial model still excludes binary64 rounding and overflow.
Scalar IEEE-754 and symbolic collection arithmetic share binary64 operators.
They preserve the distinction between JS equality and SameValue.

For symbolic collections, use `// @collections infer` in place of
`// @collections` to request [checked heap and recursion candidates](../crates/tsrs_proof/tests/fixtures/progress.ts).
The checker derives reference equalities from simple returns, field writes,
Map updates and Set insertion. It tries to preserve prior writes across
`while` loops. For an array drained with `pop()` it tries an upper bound
from the entry length, zero length at exit and strict decrease on each
back edge. A tail call after a pop can use the same length as its
recursive measure. Every inferred summary is checked in the function body,
including base cases, entry premises and calls to measured functions.
The solver checks aliasing in the ordinary shared heap. If a candidate
fails, verification fails. Supply explicit clauses for other traversals,
branches, writes that invalidate earlier facts or different measures.

### Concrete graphs and schedules

[Node observation helpers](../tools/proof-runtime.mjs) work on original
references. Both the [heap API](../tools/proof-runtime.d.mts) and the
[queue API](../tools/proof-queue.d.mts) include TypeScript declarations.
Run `node --test tools/proof-runtime.test.mjs` to exercise the heap helpers.

```js
import { heapSession, schedules } from "./tools/proof-runtime.mjs";

const session = heapSession();
const a = { count: 0 };
a.self = a;
const graph = session.snapshot([a, a]);
const [copy, alias] = session.restore(graph);
console.assert(copy === alias && copy.self === copy && copy !== a);

const observed = await session.observe([a], () => ({
    then(done) { a.count++; done(a); }
}), { modifies: [[a, "count"]], preserves: [[a, "self"]] });
console.assert(observed.result === a && observed.violations.length === 0);

for await (const run of schedules(post => {
    let count = 0;
    post("first", () => { count++; });
    post("second", () => { count *= 2; });
    return { finish: () => count };
})) console.log(run.order, run.result);
```

Snapshots use an iterative walk of own descriptors and prototypes.
They preserve aliasing, cycles, symbol keys, sparse arrays, Map and Set
order, and shared backing buffers of ordinary fixed-size typed views.
Restore uses the original session's in-memory snapshot. It allocates
fresh data objects and shares symbols, intrinsic prototypes, registered
class prototypes and ordinary untracked functions. IDs retain references,
so keep sessions short-lived. Use the same session for construction,
snapshot and restore.

```js
class Cell {
    #next;
    static {
        session.registerPrivate(Cell, {
            allocate: () => new Cell(),
            has: x => #next in x,
            read: x => [x.#next],
            write: (x, [value]) => { x.#next = value; }
        });
    }
    link(x) { this.#next = x; }
    next() { return this.#next; }
}
const cell = new Cell();
const pair = session.revocable(cell, {});
cell.link(pair.proxy);
const frame = { count: 0 };
const inc = session.closure(frame, f => () => ++f.count);
const get = session.closure(frame, f => () => f.count);
const [c, p, i, g] = session.restore(session.snapshot([cell, pair, inc, get]));
console.assert(c !== cell && c.next() === p.proxy && p.proxy !== pair.proxy);
i();
console.assert(g() === 1 && get() === 0);
p.revoke(); // the original pair remains live
```

* Construct proxies through `session.proxy(target, handler)` or
  `session.revocable(target, handler)`. The session reconstructs the target,
  handler, callable shape, revocation state and matching revoker without
  invoking traps. Untracked proxies are opaque.
* Register each private instance brand from its class scope. Supply a
  side-effect-free allocator for a fresh branded instance, a dense array
  of slot values and a writer that assigns those slots after relinking.
  Use the optional `has` test when prototypes can change. Otherwise the
  session relies on the prototype chain. Static private state is shared.
* Use one explicit environment per activation. The factory must return a
  fresh function of the same callable and constructor shape and defer
  reading the environment until invocation. `trackClosure(fn, frame, factory)`
  also registers an existing function that already uses this frame.

Adapters are trusted code. JS reflection cannot discover arbitrary private
slots or lexical environments. Unregistered state can stay shared or be
lost on restore. Restoration rejects known opaque objects and unsupported
internal slots. Use ordinary data graphs with standard builtins.

`observe` awaits the returned value using native thenable assimilation.
It records the actual fulfillment or rejection, including changes to
detached input nodes. A rule `[object]` covers all own changes and
`[object, key]` covers a field. Inspect `violations` and `opaque` separately.
Private slot changes and revocation require whole-object permissions.
The observation compares boundary states only. It cannot detect reads,
temporary writes or work that occurs after settlement. A pending promise
can keep it waiting indefinitely.

`schedules` replays fresh deterministic finite scenarios and enumerates
interleavings preserving FIFO within each named source. Jobs can enqueue
more work. They are called synchronously and return values are ignored.
Supply an async `checkpoint` alongside `finish` to drain host work between
jobs. The helper does not control timers, I/O or the native event loop.
Neither helper issues a static proof verdict.

#### Derive models from TypeScript

Run `cargo build --profile dev -p tsrs_cli -p tsrs_testrunner` first. The Node
front end uses `target/debug/tsrs --proof --proof-model-ast file.ts` to obtain
a checked syntax tree with source coordinates. Pass `--bin` for another local
build of this fork. The checker uses strict ESNext and DOM libraries in a
virtual filesystem. The model interpreter reads syntax. It never imports
or evaluates the input module as a Node program.

```sh
node tools/proof-model.mjs crates/tsrs_proof/tests/fixtures/thenables.ts --entry deferred
```

The JSON distinguishes successful extraction (`modeled`) from an unsupported
operation, compiler error or exhausted budget (`inconclusive`, nonzero exit).
Check the result kind and any property verdict separately. For example, an
accurately modeled worker deadlock has a complete graph and a failing
`completion` verdict. An execution trace can finish with a pending promise.
The command does not issue proof certificates or increase proof coverage.

Save this example as `target/reservation.ts`.

```ts
export async function reserve(available: boolean) {
  const box: any = { stock: 1 };
  const alias = box;
  alias.self = box;
  const request = {
    then(ok: any, fail: any) {
      queueMicrotask(() => {
        if (available) ok(alias);
        else fail(box);
        fail(0);
      });
    }
  };
  try {
    const item = await (request as any);
    item.stock--;
  } catch (reason) {
    box.failed = reason === box;
  }
  return alias;
}
```

```sh
node tools/proof-model.mjs target/reservation.ts --entry reserve --args '[true]'
node tools/proof-model.mjs target/reservation.ts --entry reserve --all-booleans
```

The first invocation follows one input. The second enumerates the Cartesian
product of all required Boolean parameters in a fresh environment per case.
This covers both parameter choices for this example. The modeled environment
has one FIFO microtask queue and standard builtins. The job log includes
registration, dispatch, adoption, ignored late settlers and heap writes.
Object IDs are local to one execution. The final heap is captured after
the queue drains, including mutations after the entry function returned.

```js
import { deriveModels, modelHeap } from "./tools/proof-runtime.mjs";
const report = deriveModels("target/reservation.ts", { entry: "reserve", allBooleans: true });
if (report.kind !== "boolean-domain") throw Error(JSON.stringify(report));
for (const run of report.cases) {
  const p = run.promises.find(p => p.id === run.result.ref);
  if (p.state !== "fulfilled") throw Error(p.state);
  const [box] = modelHeap(run, [p.value]);
  console.log(run.inputs[0], box === box.self, box.stock);
}
```

Use the programmatic `args` option for aliased or cyclic inputs. CLI JSON
cannot express those directly. The interpreter copies ordinary input data
with one identity map. Use `modelHeap(run, [run.result, ...run.inputs])` to
reconstruct synchronous data roots together for `equivalentHeaps` or
`disjointHeaps`. References, arrays, Map keys, Set entries, signed zero,
undefined and NaN survive the JSON round trip. Reconstruction refuses
reachable functions, accessors and promise objects. Select the fulfillment
or rejection value explicitly. Use `--entry '<module>'` for initialization
alone and inspect `bindings`. With one function declaration the default
entry calls it after initialization.

The interpreter handles lexical bindings, closures, ordinary object literals,
method calls, simple getters, array elements, selected Map and Set operations,
branches, while and counted let loops, live for-of iteration over standard
arrays, Maps and Sets with a single lexical binding, try/catch/finally, async functions,
await, queueMicrotask, new Promise, resolve, reject, then, catch and array
inputs to all, race, any and allSettled. An AggregateError from a failed
any is unsupported. Unsupported syntax reached on a path stops extraction.
Examples include arbitrary imports, classes, Proxy traps, host I/O, timers,
prototype modification and dynamic code. Type assertions are erased.
Assume strict module semantics and valid runtime inputs for the selected
signature. The default `--limit 10000` bounds interpreter steps across cases
or states in a worker product. An incomplete graph cannot certify completion.

For closed queue-only functions, extraction also produces a finite grammar
of unconditional registrations. For example,
`export function grow() { queueMicrotask(grow); queueMicrotask(grow); }`
has a reachable production cycle. The result has `kind: "fifo"` and
`fifo.drains: false`, even though no finite trace drains this queue.
Each rule appends finitely many jobs and FIFO eventually dispatches every
job at a finite position. This argument applies to the recognized named
functions and closed arrow callbacks. General state-dependent recursion
uses the bounded interpreter.

**Workers.** Save the launcher as `target/start.ts` and the handler as
`target/increment.ts`. Use a directory with no conflicting files.

```ts
export function start() {
  const data = new SharedArrayBuffer(4);
  const a = new Worker(new URL("./increment.ts", import.meta.url), { type: "module" });
  const b = new Worker(new URL("./increment.ts", import.meta.url), { type: "module" });
  a.postMessage(data);
  b.postMessage(data);
}
```

```ts
self.onmessage = (event: MessageEvent<SharedArrayBuffer>) => {
  const view = new Int32Array(event.data);
  Atomics.add(view, 0, 1);
};
```

Run `node tools/proof-model.mjs target/start.ts --entry start`. The two
agents each increment the same cell. The extractor reads local TypeScript
worker modules below the launcher directory, recognizes one posted shared
buffer per worker and translates straight-line Atomics operations into the
[worker model](#worker-memory-operations). It assumes successful module
loading, delivery, and a shared zero-initialized buffer of whole Int32 words.
It explores instruction interleavings. Browser startup, transfer lists,
arbitrary message protocols and non-atomic races are outside this model.
For a file of standalone worker functions with one integer view argument
use `--workers writer,reader --shared '[0,0]'` instead. Repeated names create
distinct agents. Registers are local to each agent.

#### Concrete graph and temporal checks

The static `@collections` predicate `separated(a,b,...)` requires two or more object roots
in disjoint regions closed under modeled data cells and live Map and Set keys.
It uses an existential coloring of addresses and a universal check on edges.
Incoming references from outside either region are allowed. A shared descendant
violates separation even if the roots differ. Prototypes and hidden closure slots
are outside this relation. This concerns the SMT cell model, which may contain
extra unconstrained slots. For example, `@requires separated(a,b)` proves
`@ensures a.v !== b` if the field is untouched. Writing `a.v = b` invalidates
the guarantee. Use `@modifies` separately for write permissions.
The related `reachable(a,b)` requires two objects and holds when no forward-closed
region contains `a` while excluding `b`. This includes the zero-length path.
These predicates use quantified arrays and can exceed solver budgets.

The Node module `tools/proof-runtime.mjs` also exports the following helpers.

- `equivalentHeaps(leftRoots, rightRoots, { anchors })` compares reachable ordinary data
  records, arrays, Map and Set, checking aliases, descriptors, key order and SameValue.
  Pair corresponding input references in `anchors`. Unreachable allocations are irrelevant.
  `disjointHeaps(...regions)` checks that arrays of roots own disjoint reachable objects.
  Use ordinary data only. Private slots, exotic objects and altered prototypes are outside
  the model. Detected proxies and accessors give null without invoking traps or getters.
- `schedules(create, { nativeCheckpoint: true })` waits for a Node immediate after setup
  and each job. This runs native Promise combinators and thenables concretely. Pass
  `{ signal }` as a third argument to `post` to skip a cancelled callback. Host I/O
  and nonterminating microtask chains can interfere with replay.
- `scheduleGraph` exhaustively explores a model supplied as synchronous, deterministic
  jobs. Use scalar cells only. All persistent state must be in the model. External state,
  identity of the callback context, ambient time, native asynchronous work and changes to
  the job table invalidate this argument. `post(source, id)` and `microtask(id)` append
  named jobs. Microtasks run first. A job may use `abort(reason)` with a scalar reason,
  inspect `signal` and perform Atomics operations on `memory`, an isolated shared Int32
  view recreated for each transition. Model workers as named sources with one
  interleavable action per job. This omits weak memory, blocking waits and actual worker
  execution. Add source names to `workers` to give each of them a separate microtask queue.
  Microtasks preempt only their own agent. The `@microtask/` prefix is reserved.
  Other sources share the main queue.

```js
import { scheduleGraph, checkSchedule } from "./tools/proof-runtime.mjs";
const graph = scheduleGraph({
    initial: { done: false },
    tasks: [["io", "deliver"]],
    microtasks: ["spin"],
    jobs: {
        spin(state, queue) { queue.microtask("spin"); },
        deliver(state) { state.done = true; },
    },
});
console.log(checkSchedule(graph, { eventually: s => s.vars.done }));
```

The repeated microtask produces a cycle avoiding delivery. `checkSchedule` returns
`holds`, with a counterexample trace on failure. It supports `always`, `never`,
`eventually`, a predicate `until` maintained before the eventual target, and
`response: { when, then }` for repeated requests. `done` checks quiescent states
for deadlock. `noStarvation` detects a cycle that leaves a source continuously
queued without dispatch. No fairness assumption is added. Repeated states represent
unbounded runs. Exceeding `limit` (default 10,000 states) yields an incomplete graph
and null verdict.

For general LTL, `checkLtl(graph, formula)` accepts Boolean constants and pure
state predicates, with prefix arrays for `!`, `and`, `or`, `=>`, `X`, `F`, `G`,
`U` and `R`. For example, `["G", ["=>", request, ["F", delivered]]]`
requires every request to be followed by delivery, possibly immediately.
Terminal states repeat forever. The checker searches the product of the graph
and a tableau for the negated formula for an accepting cycle. Failure includes
a trace and the index where the repeating suffix begins. Product exhaustion
(default 50,000 nodes, with a separate expansion budget) yields null.

`equivalentSchedules(a, b, observeA, observeB)` checks a bisimulation over FIFO source
labels with user-selected arrays of SameValue observations. `terminalSchedules(graph)`
enumerates representatives for terminal results on acyclic graphs using sleep sets,
commuting two steps only when both orders reach the same state. Use the complete
graph for temporal checks. These results concern the supplied transition system.
They do not establish that arbitrary TypeScript implements that system.

#### Regular heaps and unbounded queues

The following APIs are exported by `tools/proof-runtime.mjs`. They check
explicit descriptions supplied by the caller. Use immutable, trusted models
and pure, deterministic transition functions. Encode every persistent state
change in the model. A positive verdict concerns that description.

```js
import { equivalentRegularHeaps, separateRegularHeap } from "./tools/proof-runtime.mjs";
const chain = {
  roots: [{ fresh: "link" }, { fresh: "link" }],
  nodes: { link: { next: { fresh: "link" }, value: 1 } },
};
const alternating = {
  roots: [{ fresh: "a" }, { fresh: "b" }],
  nodes: { a: { next: { fresh: "b" }, value: 1 }, b: { next: { fresh: "a" }, value: 1 } },
};
console.log(equivalentRegularHeaps(chain, alternating), separateRegularHeap(chain)); // true true
```

Each `fresh` edge denotes a distinct allocation at that position, including
each recursive occurrence. A `ref` edge denotes one shared named object per
rule name. Two links to `{ ref: "link" }` therefore share an identity. Rules
describe ordinary mutable data records with primitive leaves. Use ordered
fields, including symbols, and plain data descriptors. The algorithm closes a
finite relation on rule pairs, checks SameValue leaves and maintains a bijection
on named identities. Mixed fresh and named correspondences can yield null.
`separateRegularHeap(model, [[0, 1], [2]])` allows sharing inside the first
group but forbids sharing with the third root. The default separates all roots.
This representation covers infinite regular unfoldings with finite shared
backbones. It cannot describe arbitrary cross-links between fresh instances.

```js
import { checkUnboundedQueue, checkThenable } from "./tools/proof-runtime.mjs";
const growing = checkUnboundedQueue({
  initial: "start", queue: ["grow"], prefix: 2,
  step: () => [{ next: "active", append: ["grow", "grow"] }],
  safe: state => state !== "error", eventually: state => state === "active",
});
const adoption = checkThenable({
  initial: "new", invoke: "call", requireSettlement: true,
  step: (_, job) => job === "call"
    ? [{ next: "waiting", append: ["finish"] }]
    : [{ next: "done", events: [["resolve", "ok"], ["reject", "late"]] }],
  safe: (_, kind, label) => kind === "pending" || (kind === "fulfilled" && label === "ok"),
});
console.log(growing.holds, adoption.holds); // true true
```

Control states and jobs are strings. Each dispatch consumes the head and
chooses any returned transition, appending its jobs in order. Include all
possible choices. The first `prefix` jobs remain exact (default 3). A longer
tail represents every nonempty word over its set of job names. The checker
branches over the next letter and whether the tail ends. It checks safety
and optional eventuality over all maximal paths without fairness. An exact
violation returns false. A suspect abstract trace or exhausted state budget
returns null. Increase `prefix` to refine order or `limit` to explore more
states. Queue length itself has no cap.

`checkThenable` models a single resolver pair. The initial job may throw.
Resolve and reject events carry string labels for terminal outcomes. First
settlement wins. A throw in another job is outside this model. Model nested
adoption explicitly in the control states before reporting a terminal result.
Requiring settlement checks for pending cycles and pending drains. This is
a static check of the supplied protocol, with no extraction of arbitrary JS.

#### Worker memory operations

```js
import { atomicGraph, atomicRegister, workersFinished, checkSchedule } from "./tools/proof-runtime.mjs";
const graph = atomicGraph({
  shared: [0],
  agents: {
    reader: [{ op: "wait", index: 0, args: [0], into: "status" }],
    writer: [{ op: "store", index: 0, args: [1] }, { op: "notify", index: 0 }],
  },
});
console.log(checkSchedule(graph, { done: workersFinished }).holds); // true
for (const state of graph.states.filter(workersFinished)) {
  console.log(atomicRegister(state, "reader", "status")); // ok or not-equal
}
```

Initialize shared storage with Int32 words. Each agent runs a finite list
of atomic instructions. Each instruction is an interleaving point. The
optional `view` names a JS integer typed array, including BigInt views.
The index is in view elements. Numeric operands are literals and strings
refer to earlier registers on that agent. Use load, store, add, sub, and,
or, xor, exchange, compareExchange, indefinite wait and FIFO notify.
Waiters share a list by byte address. An empty set of runnable queues can
still contain blocked agents. Check `workersFinished` to detect deadlock.
This model covers sequentially consistent atomic operations. Ordinary
racy loads, tearing, wait timeouts, worker creation and host scheduling
are outside its scope.

#### Reconstructing hidden state by replay

Use `replaySession` when you control construction and can reproduce all
operations from a fresh start. The implementation uses native JS allocation,
including private brands, closure cells and revocable proxies. No class
adapter, closure registration or proxy wrapper is required.

```js
import { replaySession } from "./tools/proof-runtime.mjs";

const history = replaySession(() => {
    let calls = 0;
    class Box {
        #count = 0;
        inc() { calls++; return ++this.#count; }
    }
    const box = new Box();
    return { box, pair: Proxy.revocable(box, {}), calls: () => calls };
});
const box = history.get(history.root, "box");
const inc = history.get(box, "inc");
const first = history.call(inc, box);
const mark = history.snapshot();
history.call(inc, box);
const values = history.restore(mark);
console.assert(values[first.index] === 1 && values[0].calls() === 1);
console.assert(values[0].box === values[box.index]);
```

Record synchronous `get`, `set`, `call` and `construct` operations with
primitives or handles from this session. A handle records its slot and
whether the operation threw. Restore returns the fresh root at index zero
and subsequent results or thrown values in operation order. The replay
compares completions, primitive values and aliasing between observed handles.
A mismatch aborts reconstruction. Allocate all observed objects and
functions inside the factory. Unique symbols must be reproducible by
identity. Native Promise results are unsupported.

Restore re-executes the factory and the entire recorded prefix, including
traps and getters. Only use deterministic, isolated code without I/O,
external mutations or asynchronous work. The checks cannot detect all
hidden divergence. An arbitrary running VM or an existing unrecorded
object cannot be reconstructed this way.

### Checking semantics and changes in trust

Build the CLI first. With Node supporting stripTypeScriptTypes, run
`node tools/fuzz/proof.mjs --seed 41 --cases 100`. The generator executes
closed TypeScript examples in Node, uses the observed results as strict
postconditions and compares instrumented JS with Object.is. Inputs and
witnesses are saved under `target/proof-fuzz`. Add `--mutate` to replace each
generated return with a deliberately wrong constant and require a failed
postcondition for every mutant. A compilation failure does not count.

Save unfiltered `--proof-json` output before and after a change as UTF-8.
Run `node tools/proof-trust.mjs before.json after.json`. The diff includes
source hashes, mode, arithmetic backend, status, core validation and added
or removed assumptions per function. Exit status 1 requests review for
changes such as added assumptions, lost coverage or a backend switch.
A file hash change alone is informational. Use `--runtime-only` in place
of the second filename to explicitly record the loss of static coverage.
The tool compares reports supplied by the caller and does not authenticate them.

### Project verification and proof coverage

Start with the public entry point and let the proof parser follow relative imports and
re-exports. The example uses a linked TypeScript project in `src`. Use a new path for
each saved baseline.

```sh
target/debug/tsrs --proof --proof-project-root src --proof-discover src/index.ts --proof-cache-dir target/proof-cache --proof-jobs 4 --proof-coverage --proof-api-save target/v1.json
target/debug/tsrs --proof --proof-project-root src --proof-discover src/index.ts --proof-cache-dir target/proof-cache --proof-jobs 4 --proof-min-coverage 80 --proof-api-check target/v1.json
```

The first file defines the public exports, including renamed and re-exported functions.
List extra roots explicitly to include disconnected modules. Discovery uses the existing
relative TypeScript resolver and rejects dependencies outside the canonical root.
There is no tsconfig glob, paths mapping or npm package discovery. The project still
undergoes type checking and lowering on every invocation.

* `--proof-public` requires each public function to verify with an explicit guarantee.
  Trusted declarations, unknown entry feasibility and contradictory premises fail this
  gate. Without a project root, use one file with direct function exports.
* `--proof-api-save` and `--proof-api-check` include the public gate. Added exports are
  allowed. A new transitive `@assume` or `@trusted` axiom on an existing export fails
  comparison, including discharged assumptions. See [baseline version 2](proof/quality.md#api-review).
  The old preconditions must imply the new ones and the new postconditions
  must imply the old ones. For kernel formulas the checker attempts a checked implication
  proof. Other modes require retained clauses. Changed exception or collection contracts,
  incompatible lowered signatures and removed termination or safety guarantees require
  review. The comparison is conservative. Rewording a clause can trigger review.
  Compare versions with the same verifier. This is a contract snapshot of the supported
  function subset. Type aliases, interfaces and the full TypeScript declaration surface
  still need a separate compatibility check.
* `--proof-coverage` reports the fraction of all loaded functions that verified with an
  explicit postcondition, exceptional guarantee, no-throw clause or collection frame.
  The denominator includes trusted and unverified code. Inferred-only facts, inconsistent
  entries and literal `true` postconditions receive no credit. Kernel tautologies that can
  be proved without premises are also excluded. This heuristic cannot measure whether
  a specification expresses the intended behavior. `--proof-min-coverage 80` exits with
  failure below 80 percent or when no functions are present.
* `--proof-json` includes unfiltered `coverage` totals, per-module counts, proved and
  attempted obligations, kernel and core counts, and verified functions marked
  `@total`. Kernel coverage does not report certificate issuance. An SMT query group
  counts as a single report obligation. A display filter cannot evade a policy.
  Policy diagnostics go to stderr. Check the process status as well as the JSON.
* `--proof-jobs N` permits 1–64 workers (default 1). The verifier distributes functions
  or independent obligations of a single function, retains report order and propagates
  failed dependencies after workers join. A solver receives one batch at a time.
* `--proof-timeout-ms N` sets the wall clock budget per external solver invocation
  (default 12000, maximum 3600000). The SMT query can have a shorter internal timeout.
  `--proof-memory-mb N` requests a Z3 allocation limit per solver, including the native
  executable's memory switch. This excludes Node, WASM and OS overhead. Multiply by
  concurrent workers when sizing CI. A model replay uses a separate invocation.
  Failure or timeout on a required validity query cannot produce a proof.

### Executable counterexamples

Run [the generator](../tools/proof-counterexample.mjs) only on trusted, deterministic,
side-effect-free modules. The command imports and executes the original TypeScript in
Node child processes, potentially many times. The children have normal user permissions.
Regular `--proof` never runs this generator. Use a Node version with native TypeScript
stripping, a directly exported function and a fresh output filename.

Save the following example in `target/precision.ts` and configure
[Z3](#optional-z3-arithmetic).

```ts
// @ieee754
// @requires x >= 0
// @ensures result > x
export function increment(x: number): number { return x + 1; }
```

```sh
node tools/proof-counterexample.mjs --source target/precision.ts --fn increment --out target/precision.test.mjs
node --test target/precision.test.mjs
```

The generator asks the CLI for a fresh failed contract and checks concrete preconditions
and postconditions in JS. It tries smaller scalar inputs, including the binary64 precision
boundary. The emitted test should fail on the original code. After correcting the program
or clarifying its intended domain, review the test's assumptions. The test retains the
original contract. Use `--format vitest` or `--format jest` for alternative test imports
in a configured runner. The default uses `node:test`.

Supported witnesses include closed scalar calls, numeric and Boolean models, and finite
queue races with simple identity clauses. The latter rebuild shared object references,
selected data fields and task order using the local queue host. Specialized heap slots,
arbitrary formulas, exceptions, cyclic adoption and general host events are outside this
generator. Unknown properties may be absent from the reconstruction. A test is written
only after a concrete postcondition violation is reproduced twice. A failed proof alone
does not establish an executable defect.

### Independent checks and mutation campaigns

```sh
target/debug/tsrs --proof --proof-save-certificates target/basic.json crates/tsrs_proof/tests/fixtures/basic.ts
node tools/proof-check.mjs target/basic.json
target/debug/tsrs --proof --proof-replay-certificates target/basic.json crates/tsrs_proof/tests/fixtures/basic.ts
node tools/fuzz/proof.mjs --seed 41 --cases 100 --mutate --structural
```

The [independent checker](../tools/proof-check.mjs) implements proof constructors
and exact rational Farkas arithmetic with JS BigInt. It checks the sequents supplied
in a flat kernel certificate. Use CLI replay to regenerate the obligations and bind
them to source. The independent checker alone cannot detect an omitted obligation,
a substituted source program or an incorrect lowering.

The fuzzer compares generated cases with instrumented execution over both Boolean inputs.
`--structural` mutates alias selection, arithmetic, branches and asynchronous behavior.
Only mutants that change the observed result count. Each must fail a postcondition.
Repeat `--engine /path/to/shell` to run the original and emitted scripts under additional
JS shells such as d8, SpiderMonkey or JavaScriptCore with Promise job draining and
`print` support. The command records inputs and reports under `target/proof-fuzz`.

[ProofLaws.lean](../crates/tsrs_proof/ProofLaws.lean) isolates small mathematical models
of ordinary data slots, one-shot resolution and a descending dispatch rank. Run
`lean crates/tsrs_proof/ProofLaws.lean`. These laws cover only their definitions.
The correspondence between the Rust implementation and those definitions remains trusted.

### Lean 4 goal export

```sh
target/debug/tsrs --proof --proof-mode strict --proof-emit-lean target/Goals.lean crates/tsrs_proof/tests/fixtures/specs.ts
lean target/Goals.lean
```

For one source with kernel obligations this writes named Prop definitions in
TsrsGoals, universally quantifying rational and proposition variables and
including path hypotheses. Prove the goals in a separate module importing
Goals. Type checking the file only checks that the propositions are well formed.
Failed goals can be exported and still cause a failing CLI status. Trusted
declarations, external SMT obligations, replay and runtime-only mode are excluded.

### Local heap and protocol objects

Add `// @heap` to enable the [heap examples](../crates/tsrs_proof/tests/fixtures/heap.ts).
Each allocation creates a distinct address. Local references can be reassigned, selected by
a branch, compared for identity, stored in fields and linked into cycles. Field reads and
writes use checked array indices. Dereferencing `null` fails the bounds obligation even with
a TypeScript non-null assertion.

- Kernel mode supports up to 256 allocation sites and 128 distinct field names across
  different object layouts. Each field name has a consistent numeric, boolean or nullable
  reference type. Each site can run once per invocation.
- Combine `@heap` with `@nonlinear` for fresh allocation inside loops. The [list example](../crates/tsrs_proof/tests/fixtures/induction.ts)
  appends one node per iteration. There is no fixed bound on the number of nodes or
  iterations in the proof. A common nonempty field layout is required. Each field has
  a separate SMT array. The verifier proves equal column lengths and bounds for live
  local references at loop boundaries. Invariants may mention `head != null` and direct
  numeric fields such as `head.value == i`. This model uses mathematical real arithmetic.
  The emitted JavaScript still depends on host memory, array limits and number precision.

Both static modes exclude escaping references, prototypes and interprocedural heap effects.

The [protocol examples](../crates/tsrs_proof/tests/fixtures/protocol.ts) cover finite
generators, numeric array iterators and local object literals with user-defined methods.
Aliases share the iterator state. For generators, `next()` snapshots the step, including
a terminal numeric return when present. Reading an exhausted step as a number fails
verification. Generators also support `return()`, `return(number)` and `throw(number)`.
Custom iterators can implement parameterless `next`, `return` and `throw` methods
with scalar state updates followed by a literal step with a boolean `done` and optional
numeric `value`. Their symbol method, if present, must return `this`. Use direct calls in
the declaration scope and await each async step. Static inlining excludes nested calls,
suspension in a method body, arbitrary receivers and general iterator cleanup.

Promises capture scalar outcomes at creation. The subset includes `resolve`, `reject`,
expression-bodied executors with one immediate settlement, closed numeric `then` and
`catch` callbacks, and empty or literal-returning `finally` callbacks. Use array literals
of immediate values or local handles for `race`, `any`, or destructured `all` and
`allSettled`. For competing reaction chains in one turn, registrations on a pending
promise wait for its parent job and join the tail of the FIFO queue on settlement.
The verifier rejects uncertain ordering across suspension or loops, all-rejected `any`
and rejected `all` inputs.

[Explicit microtasks](../crates/tsrs_proof/tests/fixtures/microtasks.ts) support
`queueMicrotask` and standalone `Promise.resolve(literal).then` with parameterless
block callbacks. Chains can use `then`, two-handler `then` and `catch` on
immediately fulfilled or rejected scalar promises. The
[thenable examples](../crates/tsrs_proof/tests/fixtures/thenables.ts) use local
objects and aliases. Extra identifier-named scalar literal properties
are allowed except for prototype setters. When reactions ignore the payload,
resolver calls can use initialized number and Boolean bindings and additional
literal arguments. Effectful extra arguments are rejected.
For a final `if (flag) ok(1); else fail(2);` in a local resolver job, the
checker snapshots the Boolean binding when choosing the settlement. A
different job may overwrite it before the selected reaction runs. This
join requires one pair of parameterless, single-step handlers containing
supported scalar assignments. Each branch calls a resolver directly with
literal arguments. For example, the following verifies for both inputs.

```ts
// @ensures (old(flag) => result == 1) && (!old(flag) => result == 2)
export async function choose(flag: boolean): Promise<number> {
  let state = 0;
  const obj = { then(ok: any, fail: any) { if (flag) ok(1); else fail(2); } };
  Promise.resolve(obj as any).then(() => { state = 1; }, () => { state = 2; });
  Promise.resolve(0).then(() => { flag = !flag; });
  await 0;
  await 0;
  return state;
}
```

The model reads `then` synchronously,
including a getter that returns a supported callable or a scalar, or throws.
Callable methods, function properties and arrows run in an adoption job.
The first resolve or reject call locks settlement even while a nested
thenable is pending. Deferred settlers can use `queueMicrotask` or a
reaction to an immediately fulfilled scalar promise. Async methods can
suspend on immediate values. A standalone `await` can discard the adopted
result. A missing reaction handler still costs a job. Passing an object
through `catch` on a fulfilled chain reads its `then` getter again. Terminal async
callbacks can suspend on immediate values.

The exact local model rejects unfinished queues, cyclic adoption and
unsupported bodies, including an escaping throw from an async method.
The [lost update example](../crates/tsrs_proof/tests/fixtures/proof-quality.ts)
checks two continuations writing a shared counter. A nested job runs after
a continuation already in the queue. Use standalone `await 0` or
`await Promise.resolve(literal)` checkpoints to drain pending jobs.

```powershell
target/debug/tsrs --proof --proof-mode strict --proof-lib esnext,dom crates/tsrs_proof/tests/fixtures/microtasks.ts
```

### Static scheduling and unknown thenables

[Schedule examples](../crates/tsrs_proof/tests/fixtures/schedules.ts) use
`@collections` with Z3. In an async entry, `await input` on a parameter
can represent an unknown thenable. At each suspension the checker allows
both an arbitrary fulfillment and an arbitrary rejection. It forgets
shared heap contents, links, collection sizes and captured mutable cells.
A saved local reference keeps its identity. This covers a throwing getter,
reentrant writes and any number of intervening jobs within the modeled
heap. The proof concerns the state at completion of the function body.
It assumes unchanged object kinds and standard builtins. It cannot prove
eventual settlement or constrain later host effects. Return a primitive
to avoid another implicit thenable lookup. Active effect frames, nested
calls, iteration and dynamic handlers across suspension are unsupported.
For example, the `normalize` fixture catches any rejection and throws a
known marker. The checker proves `@signals exception === marker` and
rejects a version that rethrows the unknown rejection reason.

For explicit scheduling, pass a fresh, isolated
[`taskQueue()`](../tools/proof-queue.mjs) as the named parameter of a
synchronous entry. Its implementation and valid choices of ready sources
are assumptions of the proof. The following example uses the
`Tasks` and `Cell` interfaces from the schedule fixture.

```ts
// @collections
// @schedule tasks
// @ensures result === first || result === second
function race(tasks: Tasks, cell: Cell, first: object, second: object): unknown {
    tasks.post("left", () => { cell.current = first; });
    tasks.post("right", () => { cell.current = second; });
    tasks.drain();
    return cell.current;
}
```

* `post(source, callback)` and `microtask(callback)` followed by `drain()`
  give each job a distinct symbolic turn. The solver checks every order
  respecting creation, FIFO within a source and microtask priority.
  Nested posts enter a source in the order their parents execute.
  Jobs share one heap and captured cells. A counterexample can include
  zero-based `job[i].turn` positions in registration tree order. Use
  `taskQueue({ order: ["right", "left"] })` to replay ordinary task choices.
* `on(source, callback)` followed by an `@invariant` immediately before
  `run()` checks arbitrary finite streams, including zero events. The
  invariant must hold initially and after any single registered handler
  from any state satisfying it. Use `taskQueue({ events: ["a", "b", "a"] })`
  for a concrete stream of registered sources.

Use one phase per function, literal source names and synchronous,
parameterless block arrows over entry bindings. Only posted jobs may
register further jobs unconditionally. Local declarations inside callbacks,
direct eval, dynamic registration and mixing the two modes are unsupported. A throw
aborts dispatch. These rules describe this explicit queue. Native timers,
I/O fairness and arbitrary host schedulers are outside the model.

#### Proving Promise settlement

[Progress examples](../crates/tsrs_proof/tests/fixtures/progress.ts) combine
`@collections`, `@schedule q` and `@total` on a synchronous function
returning `q.result()`, a native `Promise<boolean>`. In a callback,
`q.resolveWhen(condition, value)` fulfills with a Boolean and
`q.rejectWhen(condition)` rejects with `null`. The first enabled settlement
wins. Arguments must be pure Boolean expressions. Use `@ensures` for the
fulfilled result and `@signals` for rejection. Synchronous failure before
returning the promise violates the proof.

* With `post`, `microtask` and `drain()`, the checker rules out a pending
  result on every legal permutation of the finite job set.
* With `on` and `untilSettled()`, put `@decreases` and any necessary
  `@invariant` clauses immediately before dispatch. From an arbitrary
  pending state satisfying the invariant, each handler must either settle
  the promise or preserve the invariant and strictly decrease a common
  nonnegative integer measure. Even repeatedly selecting just one source
  must make progress. For concrete execution, the host follows the
  `events` prefix then repeats the first registered source.

The host must keep dispatching while pending. It can select any registered
source at every step. A host that stops delivering events can leave a
promise pending forever. This proof excludes arbitrary native event loops,
uncontrolled thenable adoption and asynchronous callbacks. Only run
`untilSettled()` on a verified or otherwise terminating scenario, since an
unproductive handler can block the calling thread.

### Runtime checks for native protocols

To use arbitrary iterator implementations, asynchronous cleanup, pending promises and
host microtasks, run the [native example](../crates/tsrs_proof/tests/fixtures/native.ts)
through the standard TypeScript emitter with separate runtime contract entry points.

```powershell
target/debug/tsrs --proof --proof-runtime-only --proof-emit-js target/native.mjs crates/tsrs_proof/tests/fixtures/native.ts
node --input-type=module -e "import { checked_interleave } from './target/native.mjs'; console.log(await checked_interleave())"
```

This single-file mode exports `checked_<name>` for annotated top-level functions with
scalar or opaque inputs and scalar or async scalar results. Opaque arguments are
passed by reference and cannot be inspected by the contract. The [Proxy example](../crates/tsrs_proof/tests/fixtures/proxy-runtime.ts)
checks the scalar result without reading or enumerating the argument in the wrapper. Call the checked export to
enforce `@requires`, `@ensures` and numeric `@signals` at that boundary. Original exports
and internal calls remain uninstrumented. The async wrapper awaits the original result
and can add a continuation observable by its caller. The host runs the original bodies.
There is no static proof, certificate or check of internal assertions in this mode.

### Optional Z3 arithmetic

Select one arithmetic mode per synchronous function. Supply `@ensures` unless
[checked inference](#checked-inference) can propose a postcondition.
The [solver examples](../crates/tsrs_proof/tests/fixtures/solver.ts) show both modes.

- `@ieee754` uses binary64 arguments and round-to-nearest, ties-to-even for addition,
  subtraction, multiplication and division. Comparisons account for unordered NaNs.
  The body can use `Number.isNaN`, `Number.isFinite` and numeric `Object.is`.
  Division in the generated JavaScript uses native JavaScript semantics.
- `@nonlinear` submits quantifier-free polynomial conditions over mathematical reals
  to Z3 (QF_NRA). Decimal literals are exact in this model. JavaScript still rounds
  at runtime, so the real-number result does not guarantee a binary64 contract.

Both modes support numeric and boolean bindings, assignments, branches, assertions
and scalar returns on every path. Use `@invariant` on `while`, `do` and classic `for` loops. The solver checks
initialization, preservation on normal and continue paths, and the invariant on break.
It checks postconditions on returns inside loops and on the symbolic exit state.
Each loop in an `@total` function needs an explicit or inferred `@decreases`. The rank must be nonnegative
when entering the body and decrease by at least one over reals or strictly over finite
binary64 values. Without a termination obligation the result is partial correctness.
General calls and exception contracts are unsupported. Queries are bounded by 8192 symbols and 256 live paths. Only an
`unsat` result for the counterexample query verifies the function. Missing configuration,
a timeout or `unknown` fails verification. **The solver and translation are trusted.**
These functions have no kernel certificate or core translation validation, and kernel
proofs cannot use their contracts as lemmas.

Set `TSRS_PROOF_Z3` to an absolute path to a trusted Z3 executable or to the installed
`z3-solver` module directory. The latter requires Node.js. For example, from PowerShell
at the repository root, with the development CLI already built, run

```powershell
npm install --prefix target/proof-tools --ignore-scripts --no-save z3-solver@4.15.4
$env:TSRS_PROOF_Z3 = (Resolve-Path target/proof-tools/node_modules/z3-solver).Path
target/debug/tsrs --proof --proof-mode strict crates/tsrs_proof/tests/fixtures/solver.ts
```

The default kernel mode has no external solver dependency. See the [LemmaScript comparison](LEMMASCRIPT.md) for differences in proof models.

### Exceptional exits

```ts
// @signals exception == old(x)
// @ensures result == old(x)
function checked(x: number): number {
  if (x < 0) throw x;
  return x;
}

// @no_throw
// @ensures result == old(x)
function recover(x: number): number {
  try { return checked(x); }
  catch (e: any) { return e; }
}
```

In the default mode, each `@signals` clause must hold when a numeric exception escapes after `finally`.
The clause can refer to the numeric payload as `exception` and to numeric or boolean inputs.
It cannot use `result`. At a call, the verifier considers a possible exceptional exit constrained
by the callee's clauses, separately from its normal postconditions. This can include paths that
are unreachable at runtime. Use `@no_throw` to rule out escaping exceptions.

## Usage

```sh
tsrs --proof [--proof-mode gradual|strict|off] [--proof-emit-js out.js]
             [--proof-strict|--proof-no-strict] [--proof-target target]
             [--proof-module module] [--proof-lib lib,...]
             [--proof-file-path relative.ts]
             [--proof-project-root dir]
             [--proof-save-certificates certs.json]
             [--proof-replay-certificates certs.json]
             [--proof-cache-dir dir] [--proof-clean-cache]
             [--proof-discover] [--proof-public] [--proof-coverage] [--proof-min-coverage percent]
             [--proof-quality] [--proof-strength] [--proof-infer]
             [--proof-no-assumptions] [--proof-no-trusted] [--proof-reject-vacuous]
             [--proof-strict-coverage]
             [--proof-api-save file] [--proof-api-check file]
             [--proof-jobs count] [--proof-timeout-ms ms] [--proof-memory-mb mb]
             [--proof-json] [--proof-list-obligations]
             [--proof-filter text] [--proof-trusted-base] file.ts...
tsrs --proof --proof-equivalent before.ts after.ts [--proof-json]
```

`--proof-mode`:

* `gradual` (default): functions with contracts or `@verified` are checked;
  `@trusted` functions contribute their contracts as axioms; other functions
  are reported as unverified.
* `strict`: every function must be verified or `@trusted`; calls to unverified
  functions are errors.
* `off`: do not verify; report every function as unverified.

The command exits non-zero if the normal checker reports a TypeScript error,
a file cannot be lowered, a proof obligation fails, or a function is rejected
in strict mode.

`--proof-emit-js out.js` writes JavaScript for the verified subset with
runtime checks.  It expects exactly one input file.  The proof front end emits
instrumented TypeScript, the normal `tsrs` checker validates it, and the
normal `tsrs` emitter produces the JavaScript; normal TypeScript compilation
is unchanged.
`--proof-save-certificates certs.json` writes JSON certificates for every
verified function of one input file. `--proof-replay-certificates certs.json`
checks those certificates against the checked/lowered program with
`replay_certificate` and no proof search; trusted or uncertified functions are
reported as not certified and skipped. Both options expect exactly one input
file.
`--proof-project-root dir` verifies all input files as one project. Paths are
the inputs' paths relative to `dir`, the first input is the entry, and relative
named imports/exports, aliased imports, default exports/imports, namespace
imports (`import * as ns`), `export *`, `export * as ns` namespace re-export
barrels and re-export chains are resolved to canonical function symbols before
verification. Project files may import each
other cyclically as long as the resulting call graph is not recursive; direct
and mutual recursive calls are supported when every recursive function has a
function-level `@decreases` measure (async recursion is rejected). Bare package
specifiers are rejected. The CLI project mode
supports verification reports, `--proof-emit-js` bundles and certificate
save/replay flags; a project bundle clears per-file export modifiers, emits
all flattened functions, and re-exports the entry module's named/default
exports under their source names.

`--proof-cache-dir dir` enables a content-addressed certificate cache. Cache
keys cover the verification mode and the function IR plus every reachable
callee IR, preserving module identity and excluding file hashes and ordinary
source coordinates. Relocated proof terms are checked against regenerated
obligations and current source spans. Explicit replay still requires exact source
provenance. A semantic change invalidates the affected kernel callers. SMT
verdicts are recomputed. See [project verification](#project-verification-and-proof-coverage). Corrupt or stale entries are
ignored and rebuilt; `--proof-clean-cache` removes only cache entries owned by
this cache before running. `--proof-json` prints the report, categorized
diagnostics and the trusted-base summary as one JSON document; cache counters
go to stderr in JSON mode. `--proof-list-obligations` prints one line per
obligation, `--proof-filter text` limits displayed functions to names/paths
containing `text`, and `--proof-trusted-base` prints per-function coverage and
assumptions. The language service adds proof diagnostics to LSP diagnostics
for files containing proof annotations, using the current editor snapshot.

The normal checker runs before lowering in the public verification APIs
(`verify_source`, `verify_file`, `verify_source_with_program` and
`tsrs --proof`), so the input must be valid TypeScript. The raw
`lower_source`/`verify_program` entry points are the proof front end used by
internal tests; they are not the public verification API. The lowering also
rejects the former prototype extensions: shorthand async return types,
type annotations on `for-of` loop variables and zero-argument `split`.

The checked pipeline lowers the `SourceFile` from the same compiler program
that type-checked the input, so checker and lowering share one source
identity and use the compiler's decoded file text (including BOM stripping).
Checker diagnostics report UTF-16 columns. `verify_source_diagnostics`
returns checker and lowering failures as categorized `ProofDiagnostic`s, and
`proof_diagnostics` exposes proof-stage failures from a report. The default
compiler options are unchanged (`strict: true`, `target: esnext`,
`module: esnext`, `lib: ["esnext"]`, virtual file `input.ts`). They can be
selected with `--proof-strict`/`--proof-no-strict`, `--proof-target`,
`--proof-module`, `--proof-lib` and `--proof-file-path`, or the
`ProofCompilerOptions` argument of `check_source_with_options`,
`with_checked_source_options`, `emit_js_with_options`,
`verify_source_with_options`, `verify_file_with_options` and
`verify_source_diagnostics_with_options`. Targets and modules are validated
against the supported option set, and `file_path` must be a safe
project-relative path under the virtual `/proof` project root. The same
selected options are used for the instrumented TypeScript check and emit.
Instrumentation is assembled as synthetic TypeScript AST nodes through
`NodeFactory` and printed with the standard compiler printer, rather than by
assembling source text. Runtime contract/loop/assertion checks, the division
helper, private implementation wrappers, typed parameters and locals, async
return types, synthetic `assume:` comments and bundle export declarations are
AST nodes; the printed TypeScript is still checked and emitted by the normal
pipeline.
Multi-file projects use `ProjectFile` with `verify_project`,
`verify_project_with_program` or `verify_project_diagnostics`;
`compiler::with_checked_project_sources` type-checks every project file in one
compiler program and maps checker diagnostics to project paths, and
`lower::lower_module_source_files` flattens functions into one program with
canonical names. `verify_project_outcome` returns the program, report and entry
export mapping; `emit_project_js` emits an instrumented JavaScript bundle with
the entry module's exports and runtime checks. Duplicate local names in
different modules receive distinct
canonical symbols, calls through import aliases resolve to those symbols, and
trusted dependency IR is bound by canonical identity in certificates. The
flattened bundle does not preserve filesystem module boundaries; it is meant
for verification, certificate replay and single-file instrumented execution.
The subset has no module-level state or initialization effects, so flattening
preserves semantics; an emission-only name remap prevents local bindings from
capturing called module functions, and export declarations are built as AST
nodes. Per-file module output is deferred until broader module semantics
justify a separate multi-file output contract.
Each lowered `Function` carries optional `module_path`, original `source_name`
and a SHA-256 `source_hash` of the source file text (computed once per file);
`FunctionReport` exposes the same fields plus the declaration span. Reports and
`proof_diagnostics` use `path:line:column` for multi-file obligations and
function errors, while single-file output keeps its existing format. The CLI
certificate save/replay lines identify functions as `path:source` when module
provenance is present.
An obligation also carries the callee module that owns a `clause_span`
(`clause_module_path`), so a cross-module `call-requires` failure reports both
the caller call site and the callee `requires` clause as `path:line:column`.
Each obligation carries a `SourceSpan` (byte offsets plus a one-based line and
UTF-16 column) and reports expose `line`, `column` and `span`; the text report
prints `line:column`. Call-precondition and postcondition obligations keep the
call/return location as their primary span and record the originating
`@requires`/`@ensures` annotation in `clause_span`.

## Annotations

Annotations are comments immediately before the first code of a function, loop
or statement. Only that node receives them; another statement or declaration
on the same line, or across a line containing code, does not inherit them:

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
| `@invariant <formula>` | before a loop | loop invariant; each annotation is checked separately at its own span and the conjunction is derived from those clauses |
| `@decreases <num-expr>` | before a loop or recursive function | termination measure; checked whenever present, and required for `@total` loops and recursive functions. It must decrease by at least 1 per iteration/recursive call and remain nonnegative |
| `@assert <formula>` | before a statement | proof obligation; the formula is assumed afterwards |
| `@assume <formula>` | before a statement | adds an assumption and records an axiom |
| `@trusted` | function | the body is not checked; the contract is an axiom |
| `@verified` | function | verify the function even without contracts |
| `@total` | function | termination and no-panic obligations; a standalone `@total` function is verified, and a `@total` caller requires an explicit `@total` on its callees |
| `@never_panics` | function | no-panic obligations (division by zero in the subset); a standalone `@never_panics` function is verified, and a `@never_panics` caller requires `@never_panics` or `@total` on its callees |
| `@no_throw` | function | proves no modeled exception escapes, including exceptional call paths |
| `@signals <formula>` | function or measured trap | exceptional postcondition on `exception`, numeric by default or a symbolic JS value in `@collections` |

Formulas use `true`, `false`, integer literals, variables, `result`, `old(x)`,
`+`, `-`, `*`, `/`, comparisons, `&&`, `||`, `!`, `=>` and `<=>`.

Normal contracts may name parameters, `result` (in `@ensures`) and
`old(param)` (in `@ensures`). Local variables and unknown names, `result` in
`@requires`, `old(...)` in `@requires`, and type-mismatched variables are
rejected at lowering. If a parameter is assigned in the function body, a bare
reference to it in `@ensures` is rejected; write `old(param)` for its entry
value. A function-level `@decreases` is accepted only on a recursive
function (direct or mutual); other functions reject it. Its expression may
name numeric parameters and linear arithmetic, and for recursive functions
the entry value must be nonnegative and every recursive call must have a
callee measure at least 1 smaller than the caller's entry measure. Boolean
equality uses `==`/`!=` (or `<=>`); for example,
`@ensures result == old(flag)` works for boolean parameters and results.

Annotations belong to the first code statement or declaration on a line.
Whitespace, line comments and multiline block comments may separate them from
that node, and all ECMAScript line terminators (`\n`, `\r`, `\r\n`, U+2028 and
U+2029) are recognised. Annotations are not inherited by later code on the
same line or by statements after executable code.
Comment ownership scans the leading trivia between a node and its first code
token, so template-literal data, regular expressions and string contents are
never treated as annotations. Adjacent block/JSDoc comments, non-breaking-space
indentation, escaped line separators in strings and all ECMAScript line
separators (including U+2028/U+2029 between code and comment) are handled.

## Supported subset

The public verification API accepts valid TypeScript from the following
subset:

* top-level function declarations (including `export function` and named
  `export default function`) with
  `number`, `boolean` or `string` parameters and `number`, `boolean`, `void`
  or `string` return types; a UTF-8 BOM is
  tolerated. Outside the [extended subset](#extended-subset), other top-level statements, anonymous `export default function`
  declarations and multiple default exports are rejected.
  Identifiers named `Error`, `Math` or `this` are reserved for the built-in
  model; other identifiers, including names beginning with `__`, are accepted,
  and generated helper, temporary and label names are allocated hygienically
  to avoid them;
* `async function`, `export async function` and named
  `export default async function` with the same parameters.
  The return annotation is `Promise<T>` for `number`, `boolean`, `void` or `string`;
  both the normal checker and the lowering reject the shorthand `T`. The
  function returns a Promise in JavaScript and `result` denotes the resolved
  value;
* `await` inside async functions, including in arguments, arithmetic,
  conditions, switch cases, string operations, array elements, top-level
  conditionals, `return` and `throw`. Every async call must have its own
  direct `await`. Parentheses, type assertions and non-null assertions are
  transparent to the raw lowering, so `await (f() as number)`,
  `await f()!` and `await await f()` are accepted there; the normal checker
  requires valid TypeScript, so public APIs need `(await f()) as number` when
  `f` returns `Promise<number>`. Use `(await f()) + 1` for arithmetic.
  In `await (f() + 1)` the addition would use a Promise, so lowering fails.
  An array access can await the local receiver or literal index, as in
  `(await a)[await 0]`. Dynamic indices on local `number[]`/`boolean[]`
  variables are supported when neither the receiver nor the index is awaited;
  dynamic string-array indices and awaited dynamic indices are rejected;
* `let`/`const` declarations with an initializer (block lexical bindings are
  predeclared, so using a name before its declaration is rejected as TDZ),
  assignment, `if`/`else`,
  `while`, classic `for`, `do`, `return`, direct function calls, `@assert` and
  `@assume`;
* prefix/postfix `++`/`--` as statements;
* `break` and `continue` inside loops;
* `switch` with numeric or boolean cases, an optional `default` anywhere
  (when no case matches, execution starts at `default` and falls through to
  following cases), general fallthrough (a case without
  `break`/`return`/`continue` continues into the next case), and `break` in
  the middle of a case rejected. Restricted bare `let`/`const` declarations
  directly inside a case or `default` clause are accepted only in a
  terminating clause when they do not shadow outer bindings, duplicate another
  clause's declaration, or get referenced from another clause, a case
  expression or the switch expression; wrap the clause in a block for any
  other case;
* `?:` conditional expressions for numeric and boolean branches anywhere an
  expression is accepted (including nested conditionals, call arguments and
  array elements), with path-sensitive branch evaluation and guarded branch
  facts; string/array branches remain rejected;
* `throw` with an expression from the verified subset or
  `new Error("message")`; a `throw` terminates the current path, so
  `@ensures` applies to normal returns only;
* `try`/`catch`/`finally` and `try`/`finally`; a caught `throw` of a number or
  boolean binds the catch parameter to the evaluated scalar payload frozen at
  the throw site, and `finally` preserves that pending payload when it
  completes normally (an abrupt `finally` completion replaces it);
  `throw new Error(...)` leaves the catch parameter unbound (using it is an
  error); catch parameters cannot shadow existing variables; `finally`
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
  `a[i]`, dynamic read indexing `a[i]` with an exact membership obligation
  `array-index-bounds` (`i == 0 || ... || i == n - 1`, so fractional rational
  indices fail), dynamic writes `a[i] = e` that update slots functionally with
  `ite(i == k, value, a[k])`, `.length`, constant element assignment
  `a[i] = e`, conditional element assignment `a[i] = flag ? e1 : e2`, fresh
  whole-array reassignment from a literal (including conditional literals),
  explicit independent copies `const copy = [...a]`, local `push`/`pop`
  statements and `let n = a.push(e)` / `let last = a.pop()` bindings (pop
  rejects an empty array on the current path), and array reads inside loops;
  outside [symbolic collections](#symbolic-collection-inputs-and-unbounded-quantifiers), arrays are local variables only (no array parameters, returns, aliases or
  string-array dynamic indices; `push`/`pop`/writes inside a loop over the
  mutated array are rejected);
* fixed-size local boolean arrays (`boolean[]`): array literals with evaluated
  boolean elements (including symbolic parameter-derived booleans), constant
  and dynamic read indexing `a[i]` in boolean contexts with exact membership
  obligations, dynamic and constant element assignment and conditional
  element assignment, `.length`, fresh whole-array reassignment from a literal
  (including `flags = [false]`), explicit `[...flags]` copies, local
  `push`/`pop`, and `for-of`/`for await` over a literal or local variable with
  snapshot semantics; boolean arrays are local variables only (no parameters,
  returns, aliases or string-array dynamic indices);
* local records (`const p = { a: 1, b: true }`, or annotated with an
  object type literal `{ a: number; b: boolean }`): object literals with
  scalar `number`/`boolean`/`string` property values (shorthand properties
  accepted), fields flattened to independent scalar bindings in source
  evaluation order, field reads, record reassignment with the same field
  layout (`p = { a: 2, b: false }`), and object destructuring
  `const { a, b: renamed } = p` / `const { a } = { a: 1 }` with optional
  object-type annotations. Mutations (`p.a = ...`) and aliases (`const q = p`) share field storage.
  The following forms remain unsupported —
  record parameters/returns, getters/setters/methods, computed names, spreads,
  optional fields, nested patterns, defaults and rest elements;
* local array destructuring `const [a, b] = ...` from array literals (including
  mixed scalar element types such as `[1, true]`), local
  `number[]`/`string[]`/`boolean[]` variables, local tuples or string `split`
  results, binding scalar variables in index order with bounds checks and
  source-order evaluation (all literal elements are evaluated even when the
  pattern is shorter); too-long literal patterns, defaults, rest and nested
  patterns are rejected;
* local tuple types (`const t: [number, boolean] = [x, x > 0]`): scalar
  `number`/`boolean`/`string` elements flattened to independent scalar
  bindings, constant indexing `t[0]`, `.length`, tuple destructuring
  `const [a, ok]: [number, boolean] = t`, and mixed array-literal
  destructuring; tuple parameters/returns, aliases, element assignment,
  dynamic indices, awaited tuple access, rest/optional/named tuple members
  and tuple type mismatches are rejected;
* local closed `Map` and `Set` values from literal constructors
  (`new Map<string, number>([["a", 1], ["b", x]])`,
  `new Set<number>([1, 2, 2])`) flattened to scalar values: `map.get(key)`,
  `map.has(key)`, `map.size`, `set.has(element)` and `set.size` with scalar
  literal keys/elements (missing or dynamic keys are rejected), constructor
  values evaluated in source order including overwritten duplicate keys;
  outside [finite specialization](#typed-local-data-and-finite-specialization) and [symbolic collections](#symbolic-collection-inputs-and-unbounded-quantifiers), Map/Set mutation (`set`/`add`/`delete`/`clear`), iteration, heap aliases,
  non-literal keys/elements and constructor forms other than one array
  literal are rejected because they require heap/identity modeling;
* trailing literal default parameters (`function f(x: number = 2)`, with
  numeric, boolean or string literals) are expanded at call sites, checked
  against preconditions and emitted as JavaScript defaults; the callee body
  must still verify for every input; optional parameters, rest parameters,
  non-literal defaults and required parameters after a default are rejected;
* restricted `for-in` over a local closed record variable enumerates its own
  keys in creation order (snapshot string array, including `break`/`continue`
  and `return`); `for-in` over arrays, strings, object literals, awaited
  iterables, typed loop bindings and loop annotations is rejected;
* `for-of` and, in async functions, `for await (... of ...)` over an array
  literal (`for (const x of [1, 2, 3])`, a string array literal
  `for (const x of ["a", "b"])` or a boolean array literal
  `for (const x of [true, false])`), a string literal
  (`for (const c of "abc")`), a local `number[]`/`string[]`/`boolean[]`
  variable, or a local string variable. Plain literals are unrolled at lowering. Variable
  iterables are expanded during symbolic execution from the concrete array or
  string value on each path (the iterable is snapshotted at loop entry, so
  reassigning a string, `string[]` or `number[]` variable inside the loop
  does not change the iteration; numeric whole-array reassignment takes effect
  for subsequent reads);
  string loop variables support string equality/concatenation, `.length`,
  indexing, string methods and `switch`; `break`/`continue` in both forms
  are supported (direct loop transfers use generated flags, while transfers
  through `try`/`finally` in a variable-iterable loop use native control flow).
  Both forms reject mixed-type elements, element assignment to the iterable
  array inside the loop, loop annotations and a type annotation on the loop
  variable;
* local string variables (`let s = "abc"`), string literals, `.length`
  (UTF-16 code units), string assignment and conditional string initializers,
  including escaped lone surrogates and surrogate pairs (`.length` counts code
  units, while string `for-of` iterates code points),
  string equality/inequality between string expressions (variables, literals,
  method results, indexing, concatenation), string concatenation between
  string expressions (variables, literals, method results, indexing, nested
  concatenation), boolean equality between boolean variables/method results,
  constant string indexing `s[i]` on concrete ASCII and Unicode strings by
  UTF-16 code unit (bounds checked, usable in
  concatenation and equality), `charCodeAt`/`codePointAt` with UTF-16 code
  units (surrogate pairs included), and string methods `charAt`, `at`, `startsWith`,
  `endsWith`, `includes`, `indexOf`, `lastIndexOf`, `toUpperCase`,
  `toLowerCase`, `trim`, `trimStart`, `trimEnd`, `trimLeft`, `trimRight`,
  `substring`, `slice`, `substr`, `repeat`, `concat`, `replace`, `replaceAll`,
  `split`, `padStart`, `padEnd`, `localeCompare`,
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
  clamped to `[0, length]`, and empty-search semantics match JavaScript;
  `localeCompare` returns 0 for identical strings and an unconstrained
  symbolic number for unequal strings (locale ordering is not modeled);
  string-
  `split` takes 1-2 arguments: a required string separator (including a string
  variable) and an optional constant non-negative limit (at most 1000); no
  separator is rejected, an empty separator splits into ASCII characters, and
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
  dynamic string indices,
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
  loops/element assignment in loops/non-string element assignment/dynamic
  indexing, `split` with more than 2
  arguments, non-string separator, non-constant/negative/too-large limit or
  non-ASCII input, split result indexing with a non-constant or out-of-bounds
  index are rejected;
* numeric and boolean expressions with linear arithmetic, comparisons,
  boolean operators and direct calls;
* `@invariant` and `@decreases` on `while`, `for` and `do` loops. Measures are
  checked whenever present and must decrease by at least 1 and stay
  nonnegative; for example,
  `while (i < n)` with `// @decreases n + 1 - i` leaves the measure
  nonnegative after the last iteration.

String parameters are symbolic. A function may assign them, pass them to
another string parameter, and return them (including as `Promise<string>`);
symbolic equality and UTF-16 length are supported. Symbolic indexing, methods and iteration remain unsupported.

It rejects duplicate function names, unsupported top-level statements,
anonymous or duplicate `export default` functions, user identifiers named
`Error`, `Math` or `this`, invalid contract
formulas (local or unknown names, wrong types, `result`/`old` in `@requires`,
bare reassigned parameters in `@ensures`, invalid or non-numeric function-level `@decreases`),
generators beyond the finite literal subset,
shorthand async return types, type annotations on `for-of` loop variables,
zero-argument `split`, optional and rest parameters, Promise parameters and
locals, Promise return types on
synchronous functions, nested Promises,
async calls without a direct `await`, and `await` or `for await` outside
async functions. Verification supports direct and mutual recursive calls in
verified or contract-bearing functions when every function in the recursive
component has a function-level `@decreases`; it checks
`function-measure-nonnegative`, `call-decreases-nonnegative` and
`call-decreases` (`M_g(actuals) + 1 <= E_f`, using the entry-frozen measure
`E_f`) and assumes the callee contract at recursive calls as the induction
hypothesis. Recursive functions without a measure, invalid decreasing calls,
and async recursive components are rejected. `@trusted` recursion is allowed
because its body is unchanged and its contract is an axiom. These
lowering checks apply even to `@trusted` bodies and in `off` mode. Calls to
user-defined functions in the right operand of `&&`/`||` are
evaluated path-sensitively (the right operand is skipped when the left operand
short-circuits, and its obligations and facts are guarded by the left
condition). User calls inside `try` require `@signals` or `@no_throw` on the callee. Division inside `try` uses the existing `@never_panics`/`@total`
flag only to decide whether a division-by-zero obligation is generated; for
other functions inside `try` a local division-by-zero obligation is generated
and must be proved without `@total`. It also rejects `break`/`continue` inside a
`try` in a literal (unrolled) `for-of` loop, `continue` inside a `try` in a
classic `for` loop, `break` inside a `try` in a `switch` case, unary `+` on
non-number operands, integer constant-folding overflow (including division),
classic `for` loops where `continue` would execute an
incrementor through a body declaration shadowing its target, and non-ASCII
`padStart`/`padEnd` padding. Variable-iterable
`for-of` loops
model `break`/`continue` through `try`/`finally` with native control flow. It
also rejects `for-in` beyond closed local records,
mixed-type
elements in either form of `for-of`, element assignment to the iterable
array inside the loop, loop annotations on either form,
`try` without `catch` or `finally`, classes outside the data-only subset,
conditionals with string/array branches, method calls other than the
supported numeric and Promise built-ins, string methods, local closed `Map`/`Set`
`get`/`has` queries and local array `push`/`pop`, property access other than
the supported `Math` constants, enum members, `.length`, local record fields and closed
`Map`/`Set` `.size`, string
plus number, dynamic string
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
  loops/element assignment in loops/non-string element assignment/dynamic
  indexing, `split` with no separator or more than 2 arguments, non-string
  separator, non-constant/negative/too-large limit or
  non-ASCII input, split result indexing with a non-constant or out-of-bounds
  index, general heap identity, record parameters and returns, heterogeneous unions,
  dynamic dispatch, tuple mutation and nested destructuring. The [extended subset](#extended-subset)
  lists the precise limits on exceptions, iteration, promises, coercion and nonlinear reasoning.
  Symbolic binary64 rounding requires [optional Z3 arithmetic](#optional-z3-arithmetic). General JavaScript execution is outside the subset.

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
* proof-term checking is bounded to a nesting depth of 32 and 16,384 nodes
  (deeper/larger terms are rejected with `ProofTooDeep`/`ProofTooLarge`), and
  direct-API formulas are walked iteratively with a depth limit of 64 and a
  node limit of 4,096; omega certificates are limited to 4,096 entries;
  `drop_formula_iteratively`/`drop_proof_iteratively` let direct-API callers
  destroy very deep values without recursive `Drop`; the checker's depth
  guard is RAII;
* rational values deserialized from JSON must have a positive denominator and
  be in canonical reduced form;
* `check` is the trusted checker; `prove` is an untrusted search that returns
  a proof term, and `prove_checked` checks it and requires its conclusion to
  equal the requested goal.

`prove_checked_term` additionally returns the checked proof term.
`vc::certificate_for_function` collects the proof terms into a replayable
`FunctionCertificate` for a verified function, and `vc::replay_certificate`
regenerates that function's obligations without proof search and checks each
supplied proof against the regenerated context and goal. Issuance requires the
function and its declared dependencies to verify, records trusted callees as
assumptions and includes certificates for verified declared dependencies. A
certificate also binds the verification mode, the function IR and the full IR
of each trusted callee. Replay validates the function IR, mode, trusted
contracts, obligation spans and dependency lists recursively.
Missing or reordered obligations, changed contexts or goals, tampered proof
terms, a changed function IR and failed or changed dependencies are rejected.
`FunctionCertificate::to_json`/`from_json` and
`certificates_to_json`/`certificates_from_json` persist batches as JSON;
parsing is not verification, so a loaded certificate must still be replayed
against the current program and mode. `ProgramCertificate` flattens
certificate dependency trees to one entry per function, eliminating shared
subgraphs; `from_certificates`, `to_json`/`from_json` and `replay_all` provide
the deduplicated program-level format used by the certificate CLI flags.
Certificates bind module provenance and the source hash through their embedded
`function_ir` (and trusted-callee IRs), so changing a file, moving a function
to another module, or renaming its source declaration invalidates replay.
Certificates saved before these optional fields were added still parse and
replay as unbound legacy certificates: supplied provenance must match the
current program, while absent provenance skips that binding. A source hash is
a freshness check, not an authenticity signature, and re-export-only modules
or unrelated files are outside a per-function hash guarantee. Certificate JSON
parsers reject inputs larger than 8 MiB before parsing, and the CLI checks
certificate file sizes before reading them.
Obligation certificates also bind `clause_module_path`; replay accepts a
missing field for legacy certificates and rejects a supplied value that does
not match the regenerated clause owner. Replay validates certificate context
and goal formulas against the kernel work limits before comparing them.
Recursive certificates record recursive call edges in
`recursive_dependencies`. Nested `replay_certificate` accepts only a direct
self edge; mutual recursion is validated atomically through
`ProgramCertificate::replay_all`, which requires every recursive SCC member
to be present and checks each member's regenerated obligations and declared
recursive edges. The proof-checking nesting guard is RAII, so a panic during
checking cannot leave the thread-local depth counter elevated.

Verification conditions are generated by symbolic execution.  Each path
carries a list of assumptions. An `if` follows a known constant condition
directly and splits paths for a symbolic condition. A `while` checks the invariant
at entry; the body is verified from an arbitrary loop-head state with the
invariant and guard assumed (so the invariant must be inductive), checks the
invariant and measure after each normal or `continue` path, and assumes the
invariant plus the negated guard after the loop. A lowered `do` loop also
verifies its first iteration from the actual entry state; later iterations use
the arbitrary head. Every loop with a measure checks that the measure is
nonnegative at actual entry before the guard is examined, as well as after
each iteration. Measures are checked whenever `@decreases` is present, and
`@total` requires every loop to have one. Calls to verified or trusted functions
produce `requires` obligations and assume `ensures`; calls to unverified
functions are allowed in gradual mode with a warning and no assumed facts.
Each `@invariant` clause produces its own loop-entry and loop-invariant
obligation at that annotation's span. Call preconditions point at the call
expression, division obligations at the division expression, assertion
obligations at the assertion, and `ensures` obligations at the active return
statement (including a `return` in `finally` that overrides an earlier return).
Multiple divisions inside one annotation formula are mapped to their individual
slash offsets.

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
assignment, division or `await`. Products can be validated through bounded polynomial normalization.  The translation-validation
report appears as `core <function>: verified=true ...` in the CLI output.

## Runtime checks

`--proof-emit-js` emits JavaScript that enforces the contracts at the
boundary:

* `@requires` is checked at function entry;
* `@signals` is checked on escaping exceptions before rethrowing the original payload;
* `@ensures` is checked after the implementation returns, including after any
  `finally` blocks, with `result` bound to the returned value and `old(x)`
  bound to the parameter's entry value. Functions with postconditions are
  emitted as a wrapper around an implementation function so the check sees
  the final return value;
* `@invariant` is checked at loop entry and after every iteration; `break`
  checks it at loop exit after any enclosing `finally` blocks, and `continue`
  runs the post-iteration checks before the next iteration;
* `@decreases` is checked at entry and after every iteration (including
  `continue`): the measure must remain nonnegative, the new measure must be at
  most the old measure minus 1, and it must also be strictly smaller so a
  floating-point stall cannot loop forever;
* `@assert` is checked at the statement;
* division uses a fresh division helper (by default `__div`, suffixed when
  needed to avoid a user identifier) that throws on a zero divisor;
* `@assume` is emitted as a comment (it is a trusted assumption);
* `@trusted` functions still get runtime checks for their contracts.

`--proof-emit-js` writes no JavaScript when verification reports a failure.

The generated TypeScript preserves `export` and `export default` modifiers,
`async function`, parenthesized `await` expressions and `for await` over
variables. Loops over
plain literals use the unrolled form. Throwing a contract error inside an async
function rejects its Promise. The normal `tsrs` checker validates the generated
TypeScript before the normal `tsrs` emitter writes the JavaScript.
Generated implementation helpers, `old(...)`/result temporaries, loop
measure/label names and lowering temporaries avoid every identifier occurring
in the program, so source names such as `__result`, `__div`, `__tsrs_impl_g`,
`__tsrs_measure_1` or `__tsrs_loop_1` cannot capture or shadow generated code.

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
  validation;
* the normal `tsrs` checker and emitter used for the instrumented TypeScript
  and the emitted JavaScript.

`verify::trusted_base_report` (and the CLI `--proof-trusted-base` flag, also
included in `--proof-json`) makes this trust explicit per function: it lists
each function's status, whether the core translation-validation pipeline
covered it, and the assumptions for uncovered functions (for example arrays,
strings, loops, calls or async code outside the scalar core subset, or a
`@trusted` contract axiom). The core pipeline validates scalar expressions,
integer/boolean comparisons, conditionals and local bindings/lets; broader
statement lowering and richer array/record types remain outside the core
subset rather than being silently claimed as validated.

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
* `async.ts`: `Promise<T>` async returns, awaited contracts, arithmetic,
  boolean and string expressions, `Math`, arrays, switch cases, conditional
  expressions, throws, and nested `for await` loops with control flow,
  `try`/`finally`, assertions and reassigned iterables.

Run the tests with:

```sh
cargo test -p tsrs_proof
```
