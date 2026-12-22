interface ValueBox { value: number }

// @requires x >= 0
// @ensures result == x
export function passThrough(box: ValueBox, x: number): number {
  box.value = x;
  return box.value;
}
