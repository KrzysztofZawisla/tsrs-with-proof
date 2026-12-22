// @predicate between(v, lo, hi) = lo <= v && v <= hi
// @requires between(x, 0, 10)
// @ensures forall(i, 0, 4, result >= i)
// @ensures exists(j, 0, 5, result == old(x) + j)
export function snapshot(x: number): number {
  // @ghost let start = x
  x = x + 3;
  // @assert x == start + 3
  // @ghost start = start + 3
  // @assert between(start, 3, 13)
  return x;
}

// @ensures result == 6
export function elements(): number {
  const xs = [1, 2, 3];
  // @assert forall(i, 0, 3, xs[i] == i + 1)
  // @assert exists(i, 0, 3, xs[i] == 2)
  return xs[0] + xs[1] + xs[2];
}
