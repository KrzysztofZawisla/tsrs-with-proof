function* sequence() { yield 2; yield 4; return 6; }
async function* asynchronous() { yield 3; yield 5; return 7; }

// @ensures result == 12
export function consume(): number {
  const it = sequence();
  const alias = it[Symbol.iterator]();
  const a = it.next();
  const b = alias.next(12);
  const end = it.next();
  const after = it.next();
  if (a.done || b.done || !end.done || !after.done) return 0;
  return a.value + b.value + end.value;
}

// @ensures result == 8
export async function close(): Promise<number> {
  const it = asynchronous();
  const alias = it[Symbol.asyncIterator]();
  const first = await alias.next();
  const end = await it.return(5);
  const closed = await it.next();
  if (!closed.done) return 0;
  return first.value + end.value;
}

// @ensures result == 8
export function injected(): number {
  const it = sequence();
  it.next();
  try { it.throw(8); }
  catch (e: any) {
    const after = it.next();
    if (after.done) return e;
  }
  return 0;
}

// @ensures result == 6
export function builtin(): number {
  const it = [2, 4][Symbol.iterator]();
  const a = it.next();
  const b = it.next();
  if (a.done || b.done) return 0;
  return a.value + b.value;
}

// @ensures result == old(x) * 2 + 1
export async function chain(x: number): Promise<number> {
  const saved = Promise.resolve(x);
  x = 0;
  const doubled = saved.then(v => v * 2);
  return await doubled.then(v => v + 1);
}

// @ensures result == 9
export async function recover(): Promise<number> {
  const failed = Promise.reject(8);
  return await failed.catch((n: number) => n + 1);
}

// @ensures result == 5
export async function race(): Promise<number> {
  const p = Promise.resolve(5);
  return await Promise.race([p, Promise.resolve(9)]);
}

// @ensures result == 7
export async function anyValue(): Promise<number> {
  return await Promise.any([Promise.reject(3), Promise.resolve(7)]);
}

// @ensures result == 11
export async function collect(): Promise<number> {
  const saved = Promise.resolve(4);
  const [a, b] = await Promise.all([saved, 7]);
  return a + b;
}

// @ensures result == 7
export async function outcomes(): Promise<number> {
  const failed = Promise.reject(3);
  const [a, b] = await Promise.allSettled([Promise.resolve(4), failed]);
  if (a.status === "fulfilled" && b.status === "rejected") {
    const reason: number = b.reason;
    return a.value + reason;
  }
  return 0;
}

// @ensures result == old(x) + 2
export async function executor(x: number): Promise<number> {
  const saved = new Promise<number>(resolve => resolve(x));
  x = 0;
  return (await saved.finally(() => {})) + 2;
}

// @ensures result == 2
export async function pendingRace(): Promise<number> {
  const delayed = Promise.resolve(1).then(x => x);
  return await Promise.race([delayed, Promise.resolve(2)]);
}

// @ensures result == 6
export async function fifo(): Promise<number> {
  const a = Promise.resolve(2).then(x => x + 1);
  const b = Promise.resolve(5).then(x => x + 1);
  const c = a.then(x => x + 1);
  return await Promise.race([c, b]);
}

// @ensures result == 3
export async function registration(): Promise<number> {
  const a = Promise.resolve(2).then(x => x + 1);
  const b = Promise.resolve(5).then(x => x + 1);
  return await Promise.race([b, a]);
}

// @ensures result == 3
export function customSync(): number {
  let i = 0;
  const it = {
    [Symbol.iterator]() { return this; },
    next() { i++; return { done: i > 2, value: i }; }
  };
  const alias = it[Symbol.iterator]();
  const a = it.next();
  const b = alias.next();
  const end = it.next();
  if (a.done || b.done || !end.done) return 0;
  return a.value + b.value;
}

// @ensures result == 10
export async function customAsync(): Promise<number> {
  let state = 0;
  const it = {
    [Symbol.asyncIterator]() { return this; },
    async next() { state += 2; return { done: false, value: state }; },
    async return() { state = 8; return { done: true, value: state }; }
  };
  const alias = it[Symbol.asyncIterator]();
  const a = await alias.next();
  const b = await it.return();
  return a.value + b.value;
}

// @ensures result == 5
export async function nestedRace(): Promise<number> {
  return await Promise.any([
    Promise.reject(0),
    Promise.resolve(1).then(x => x + 1).then(x => x + 1),
    Promise.resolve(4).then(x => x + 1)
  ]);
}
