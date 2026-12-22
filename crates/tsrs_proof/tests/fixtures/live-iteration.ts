// @collections
// @ensures forallValue(k, !s.has(k))
export function eraseSet(s: Set<unknown>): void {
  // @invariant forallValue(k, !visited(k))
  s.forEach((value, key, self) => {
    self.delete(key);
    return;
  });
}

// @collections
// @ensures forallValue(k, !m.has(k))
export function eraseMap(m: Map<unknown, unknown>): void {
  // @invariant forallValue(k, !visited(k))
  for (const [k,v] of m) {
    m.delete(k);
  }
}

// @collections
// @ensures a.length === 0
export function shrink(a: unknown[]): void {
  // @invariant cursor === 0 || a.length === 0
  for (const x of a) {
    a.length = 0;
    continue;
  }
}

// @collections
// @requires from !== to
// @ensures !s.has(from)
export function replaceInPlace(s: Set<object>, from: object, to: object): void {
  // @invariant !visited(from)
  s.forEach((item, k, alias) => {
    if (item === from) {
      alias.delete(k);
      alias.add(to);
    }
  });
}

// @collections
// @requires a.length > 0 && a.length < 4294967295
// @ensures sameValue(a[old(a.length)], x)
export function appendOnce(a: unknown[], x: unknown): void {
  // @invariant cursor === 0 && a.length === initialLength
  for (const v of a) {
    a.push(x);
    break;
  }
}
