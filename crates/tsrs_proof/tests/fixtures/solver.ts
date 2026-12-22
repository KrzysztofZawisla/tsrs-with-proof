// @nonlinear
// @requires x >= 0 && y >= 0
// @ensures result >= 0
export function product(x: number, y: number): number { return x * y; }

// @nonlinear
// @ensures result >= 0
export function discriminant(x: number, y: number): number {
  return x*x - 2*x*y + y*y;
}

// @ieee754
// @ensures result == (x != x)
export function unordered(x: number): boolean { return !(x <= x); }

// @ieee754
// @requires x == 0
// @ensures result != result
export function invalid(x: number): number { return x / x; }

// @ieee754
// @requires x == 9007199254740992
// @ensures result == x
export function rounded(x: number): number { return x + 1; }

// @ieee754
// @ensures result == (x != x)
export function isNan(x: number): boolean { return Number.isNaN(x); }

// @ieee754
// @requires x == 0.1
// @ensures result != 0.3
export function fraction(x: number): number { return x + 0.2; }

// @ieee754
// @requires x == 0
// @ensures result == (1 / x < 0)
export function negativeZero(x: number): boolean { return Object.is(x, -0); }
