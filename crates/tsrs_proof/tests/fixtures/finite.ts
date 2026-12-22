type Choice = { kind: "some"; value: number } | { kind: "none" };
interface Cell { item?: Choice | null }

// @finite
// @ensures (clear => result == 0) && (!clear => result == 7)
export function narrowed(clear: boolean): number {
  const box: Cell = { item: { kind: "some", value: 7 } };
  const alias = box;
  if (box.item?.kind === "some") {
    if (clear) alias.item = null;
    const after = box.item;
    if (after != null && after.kind === "some") return after.value;
  }
  return 0;
}

// @finite
// @ensures result == 8
export function keys(): number {
  const a = { n: 1 };
  const b = { n: 1 };
  const values = new Map<object, number>([[a, 2], [b, 3]]);
  const alias = a;
  alias.n = 9;
  values.set(alias, 5);
  const seen = new Set([a, b, alias]);
  if (a === b || a !== alias || a.n !== 9 || seen.size !== 2 || values.size !== 2) return 0;
  seen.delete(b);
  return seen.has(b) ? 0 : values.get(a)! + values.get(b)!;
}

// @finite
// @ensures result == 2
export function sameValueZero(): number {
  const keys = new Set([0, -0, 0 / 0, 0 / 0]);
  return keys.has(0 / 0) ? keys.size : 0;
}

// @finite
// @ensures result == 16
export function sequence(): number {
  const xs = [1, 2, 3, 4];
  const ys = xs.map((v, i) => v + i).filter(v => v > 1);
  if (!ys.every(v => v > 0) || !ys.some(v => v === 5)) return 0;
  return ys.reduce((sum, v) => sum + v, 0) + ys.findIndex(v => v === 5);
}

// @finite
// @ensures (missing => result == 1) && (!missing => result == 2)
export function nullish(missing: boolean): number {
  const a: Cell = missing ? {} : {item: null};
  return a.item === undefined ? 1 : a.item === null ? 2 : 3;
}

// @finite
// @ensures result == 132
export function insertionOrder(): number {
  const values = new Set([1, 2, 3]);
  let sum = 0;
  for (const n of values) {
    if (n === 1) {
      values.delete(2);
      values.add(2);
    }
    sum = 10 * sum + n;
  }
  return sum;
}

// @finite
// @ensures (yes => result == 12) && (!yes => result == 0)
export function tagged(yes: boolean): number {
  const item: Choice = yes ? {kind: "some", value: 12} : {kind: "none"};
  switch (item.kind) {
    case "none": return 0;
    case "some": return item.value;
  }
}

// @finite
// @ensures result == 99
export function liveRead(): number {
  const values = [1, 2];
  const alias = values;
  const mapped = values.map((value, i) => i === 0 ? (alias[1] = 9) : value);
  return mapped[0] * 10 + mapped[1];
}

// @finite
// @ensures result == 42
export function writeTarget(): number {
  const first = { x: 1 };
  const second = { x: 2 };
  const box = { ref: first };
  box.ref.x = (box.ref = second).x + 2;
  return first.x * 10 + box.ref.x;
}
