// @requires a >= 0
// @ensures result >= 0
// @trusted
function trustedAdd(a: number, b: number): number {
  return a + b;
}

// @requires a >= 0
// @ensures result >= 0
function useTrusted(a: number): number {
  return trustedAdd(a, 1);
}
