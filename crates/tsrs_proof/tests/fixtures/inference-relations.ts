// @nonlinear
export function affine(x: number, y: number): number {
  const offset = y * 3 - 7;
  x = x + offset;
  return x * 2;
}

// @nonlinear
export function choose(x: number, y: number, skip: boolean): number {
  if (skip) return y - x;
  let t = x * y;
  if (x > y) {
    t = t + x;
  } else {
    t = y - t;
  }
  return t + 5;
}

// @nonlinear
export function combine(left: boolean, right: boolean): boolean {
  const diff = left !== right;
  return !diff;
}

// @ieee754
export function divide(x: number, y: number): number {
  return x / y;
}

// @ieee754
export function copyNumber(value: number): number {
  return value;
}

// @nonlinear
export function conditional(x: number, flip: boolean): number {
  const term = flip ? 7 - x : x - 3;
  return term * x;
}
