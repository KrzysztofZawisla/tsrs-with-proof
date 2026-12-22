// @collections
// @decreases a.length
// @ensures a.length === 0 && result === a
export function emptyRec<T>(a: T[]): T[] {
  if (a.length === 0) return a;
  a.pop();
  return emptyRec(a);
}

// @collections
// @decreases items.length
// @ensures result === items && items.length === 0
export function evenStep(items: unknown[]): unknown[] {
  if (items.length === 0) return items;
  items.pop();
  return oddStep(items);
}

// @collections
// @decreases items.length
// @ensures result === items && items.length === 0
export function oddStep(items: unknown[]): unknown[] {
  if (items.length === 0) return items;
  items.pop();
  return evenStep(items);
}

// @collections
// @requires a === alias
// @ensures alias.length === 0 && result === alias
export function drainAlias(a: number[], alias: number[]): number[] {
  return emptyRec(a);
}
