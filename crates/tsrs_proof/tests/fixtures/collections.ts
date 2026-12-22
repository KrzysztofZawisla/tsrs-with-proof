// @collections
// @ensures sameValue(result, value)
// @ensures forall(i, i === 0 || sameValue(a[i], old(a[i])))
// @ensures a !== b || sameValue(b[0], value)
export function writeFirst(a: unknown[], b: unknown[], value: unknown): unknown {
  const alias = a;
  alias[0] = value;
  return a[0];
}

// @collections
// @ensures result === true
// @ensures forallValue(k, sameValueZero(k, key) || (m.has(k) === old(m.has(k)) && sameValue(m.get(k), old(m.get(k)))))
// @ensures m !== other || sameValue(other.get(key), value)
export function put(m: Map<unknown, unknown>, other: Map<unknown, unknown>, key: unknown, value: unknown): boolean {
  m.set(key, value);
  return m.has(key);
}

// @collections
// @ensures !s.has(x)
// @ensures result === old(s.has(x))
// @ensures forallValue(k, sameValueZero(k, x) || s.has(k) === old(s.has(k)))
export function remove(s: Set<unknown>, x: unknown): boolean {
  return s.delete(x);
}

// @collections
// @ensures result && s.has(NaN) && s.has(0)
export function zeroAndNan(s: Set<number>): boolean {
  s.add(-0);
  s.add(NaN);
  return s.has(0);
}

// @collections
// @requires a.length < 4294967295
// @ensures sameValue(result, x)
// @ensures a.length === old(a.length)
// @ensures forall(i, sameValue(a[i], old(a[i])))
export function roundTrip(a: number[], x: number): number | undefined {
  a.push(x);
  return a.pop();
}

// @collections
// @requires a.length > 0
// @ensures !(0 in a) && a[0] === undefined && result === old(a.length)
export function hole(a: unknown[]): number {
  delete a[0];
  return a.length;
}

// @collections
// @ensures result && exists(i, i > 1000000 && forall(j, j <= i || j > i))
export function empty(m: Map<object, number>): boolean {
  m.clear();
  return m.size === 0;
}

// @collections
// @requires isIndex(i)
// @ensures sameValue(result, x)
// @ensures i in a
// @ensures forall(j, j === asIndex(i) || sameValue(a[j], old(a[j])))
export function dynamic<T>(a: T[], i: number, x: T): T {
  a[i] = x;
  return a[i];
}

// @collections
// @ensures result === exists(i, (i in a) && a[i] === target)
export function contains<T>(a: T[], target: T): boolean {
  return a.some(x => x === target);
}

// @collections
// @ensures a.length === 0 && result === a
export function drain<T>(a: T[]): T[] {
  // @invariant a.length >= 0
  while (a.length > 0) {
    a.pop();
  }
  return a;
}

// @collections
// @ensures result === (a === b)
export function keyIdentity(m: Map<object, number>, a: object, b: object): boolean {
  m.clear();
  m.set(a, 0);
  return m.has(b);
}

// @collections
// @ensures result === existsValue(k, m.has(k) && m.get(k) === target)
export function hasValue<K, V>(m: Map<K, V>, target: V): boolean {
  for (const [k, v] of m) {
    if (v === target) return true;
  }
  return false;
}

// @collections
// @ensures result !== a && result.length === a.length
// @ensures forall(i, ((i in a) === (i in result)) && sameValue(result[i], a[i]))
export function cloneSparse<T>(a: T[]): T[] {
  return a.map(x => x);
}

// @collections
// @ensures result !== s && result.has(s)
// @ensures forallValue(k, result.has(k) === sameValueZero(k, s))
export function wrap(s: Set<unknown>): Set<unknown> {
  const out = new Set<unknown>();
  out.add(s);
  return out;
}

// @collections
// @requires isMap(rows[0]) && rows[0] === alias
// @ensures alias.has(k) && sameValue(result, v)
export function nested<K,V>(rows: Map<K,V>[], alias: Map<K,V>, k: K, v: V): V | undefined {
  rows[0].set(k, v);
  return alias.get(k);
}

// @collections
// @ensures (a[0] === a) && (result === a)
export function linkSelf(a: unknown[]): unknown {
  a[0] = a;
  return a[0];
}

// @collections
// @ensures result === forall(i, 0, a.length, !(i in a) || a[i] !== undefined)
export function allDefined(a: readonly unknown[]): boolean {
  return a.every(x => x !== undefined);
}

// @collections
// @ensures result === exists(i, 0, a.length, sameValueZero(a[i], x))
export function member<T>(a: ReadonlyArray<T>, x: T): boolean {
  return a.includes(x);
}
