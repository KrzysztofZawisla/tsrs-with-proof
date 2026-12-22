interface Vertex { value: number; next: Vertex | null }

// @collections
// @requires isRecord(root.next)
// @ensures sameValue(root.next.value, x)
// @ensures result === root.next
export function updateNext(root: Vertex, x: number): Vertex {
  const dst = root.next!;
  dst.value = x;
  return dst;
}

// @collections
// @requires root.next === link
// @ensures sameValue(link.value, x) && result === link
// @ensures root !== link || sameValue(root.value, x)
export function throughCall(root: Vertex, link: Vertex, x: number): Vertex {
  const changed = updateNext(root, x);
  return changed;
}

// @collections
// @ensures result !== root && result.next === root && root.next === result
// @ensures sameValue(result.value, old(root.value))
export function cycle(root: Vertex): Vertex {
  const node = { value: root.value, next: root };
  root.next = node;
  return node;
}

// @collections
// @ensures result === old(m.has(k))
// @ensures m.has(k) !== result
export function toggle<K>(m: Set<K>, k: K): boolean {
  if (m.has(k)) {
    m.delete(k);
    return true;
  }
  m.add(k);
  return false;
}

// @collections
// @ensures result === old(m.has(k))
export function twice<K>(m: Set<K>, k: K): boolean {
  toggle(m, k);
  toggle(m, k);
  return m.has(k);
}

// @collections
// @ensures a.length === old(a.length)
// @ensures forall(j, 0, a.length, !(j in a) || sameValue(a[j], x))
export function overwrite<T>(a: T[], x: T): void {
  // @invariant a.length === initialLength
  // @invariant forall(j, 0, cursor, !(j in a) || sameValue(a[j], x))
  a.forEach((v, i, alias) => { alias[i] = x; });
}

// @collections
// @requires a !== b
// @ensures before(s, b, a)
export function moveLast(s: Set<object>, a: object, b: object): void {
  s.add(b);
  s.delete(a);
  s.add(a);
}

// @collections
// @requires a !== b
// @ensures result === a && before(m, a, b)
export function firstKey(m: Map<object, number>, a: object, b: object): object | undefined {
  m.clear();
  m.set(a, 1);
  m.set(b, 2);
  m.set(a, 3);
  for (const [k, v] of m) return k;
  return undefined;
}
