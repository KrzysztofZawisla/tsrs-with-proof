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

// @collections
// @pure
// @reads a.owner
// @ensures sameValue(result, a.owner)
export function owner(a: Cell): unknown {
  return a.owner;
}

// @nonlinear
// @total
export function count(n: number): number {
  let i = 0;
  while (i < n) { i = i + 1; }
  return i;
}

// @nonlinear
export function square(x: number): number {
  return x * x;
}

// @ensures result == 123456
export async function reactions(): Promise<number> {
  let trace = 0;
  Promise.resolve(0).then(() => {
    trace = trace * 10 + 1;
    Promise.resolve(0).then(() => { trace = trace * 10 + 4; });
  }).then(() => { trace = trace * 10 + 5; });
  Promise.reject(0).then(() => {
    trace = 99;
  }, () => {
    trace = trace * 10 + 2;
  }).then(() => { trace = trace * 10 + 6; });
  await 0;
  trace = trace * 10 + 3;
  await 0;
  return trace;
}

// @ensures result == 12
export async function propagation(): Promise<number> {
  let trace = 0;
  Promise.reject(0).then(() => { trace = 99; }).catch(() => { trace = trace * 10 + 2; });
  await 0;
  trace = 1;
  await 0;
  return trace;
}

// @ensures result == 1
export async function lostUpdate(): Promise<number> {
  let counter = 0;
  let left = 0;
  let right = 0;
  Promise.resolve(0).then(async () => {
    left = counter;
    await 0;
    counter = left + 1;
  });
  Promise.resolve(0).then(async () => {
    right = counter;
    await Promise.resolve(0);
    counter = right + 1;
  });
  await 0;
  await 0;
  return counter;
}
