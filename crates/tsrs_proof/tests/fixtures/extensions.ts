interface Point { x: number; y: number }

// @ensures result == 5
export function shared(): number {
  const p: Point = { x: 1, y: 2 };
  const q = p;
  const r: Point = { x: 1, y: 2 };
  q.x = 3;
  return p === q && p !== r ? p.x + q.y : 0;
}

// @ensures result == old(x)
export function identity<T extends number>(x: T): T { return x; }

// @ensures result == old(x) * old(x) + 2 * old(x) + 1
export function square(x: number): number { return (x + 1) * (x + 1); }

// @ensures result == old(x)
export function choice(x: 1 | 2): number { return x; }

// @signals exception == old(x)
// @ensures result == old(x)
export function checked(x: number): number {
  if (x < 0) { throw x; }
  return x;
}

// @signals exception == old(n)
// @ensures result == old(n)
export function forward(n: number): number { return checked(n); }

// @ensures result >= 0
export function labeled(n: number): number {
  let i = 0;
  // @invariant i >= 0
  again: while (i < n) {
    i = i + 1;
    if (i < 3) continue again;
    break again;
  }
  return i;
}

// @ensures result == old(s)
export function echo(s: string): string { return s; }

// @ensures result == "ready"
export function ready(): string { return echo("ready"); }

class Box { value = 2 }
enum Code { Start = 3, Done }

// @ensures result == 6
export function box(): number {
  const box = new Box();
  const alias = box;
  alias.value = box.value + Code.Done;
  return box.value;
}

function* values() { yield 1; yield 2; }
async function* more() { yield 3; yield 4; }

// @ensures result == 10
export async function iterate(): Promise<number> {
  let total = 0;
  for (const n of values()) total += n;
  for await (const n of more()) total += n;
  return await Promise.resolve(total);
}

// @ensures result == 1
export function caught(): number {
  try { throw { code: 7, message: "failure" }; }
  catch { return 1; }
}

// @no_throw
// @ensures result == old(n)
export function recover(n: number): number {
  try { return checked(n); }
  catch (e: any) { return e; }
}

// @ensures result == 43
export function floating(): number {
  if (Number.isNaN(0 / 0) && !Number.isFinite(1 / 0) && !Object.is(-0, 0)
      && !Object.is(0.1 + 0.2, 0.3)) {
    return Number("42") + Number(true);
  }
  return 0;
}

// @ensures result >= 0
export function nested(n: number): number {
  let i = 0;
  // @invariant i >= 0
  outer: while (i < n) {
    i = i + 1;
    // @invariant i >= 0
    while (true) {
      if (i < 3) continue outer;
      break outer;
    }
  }
  return i;
}

// @ensures result == 7
export function payload(): number {
  try { throw { code: 7, message: "failure" }; }
  catch (e: any) { return e.code; }
}

// @ensures result == 5
export async function promises(): Promise<number> {
  const [a, b] = await Promise.all([Promise.resolve(2), 3]);
  try { return await Promise.reject(a + b); }
  catch (e: any) { return e; }
}

// @ensures result >= 0
export function norm(x: number, y: number): number { return x * x + y * y; }

// @ensures result.length == 2
export function unicode(): string { return "🌍"; }

class Pair { constructor(public x: number, public y: number) {} }

// @ensures result == old(x) + old(y)
export function pair(x: number, y: number): number {
  const p = new Pair(x, y);
  const a = p;
  a.x = p.x + p.y;
  return p.x;
}

interface Cell<T> { value: T }
type Choice = 1 | 2;

// @ensures result == old(x)
export function cell(x: Choice): number {
  const c: Cell<number> = { value: x };
  return c.value;
}

// @ensures result == old(x)
export function enumIdentity(x: Code): Code { return x; }
