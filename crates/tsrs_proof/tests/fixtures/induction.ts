interface Link { value: number; next: Link | null }

// @heap
// @nonlinear
// @ensures result >= n
export function buildList(n: number): number {
  let head: Link = { value: 0, next: null };
  let i = 0;
  // @invariant head != null
  // @invariant head.value == i
  while (i < n) {
    head = { value: i + 1, next: head };
    i++;
  }
  return head.value;
}

// @nonlinear
// @total
// @ensures result >= n * n || n < 0
export function squares(n: number): number {
  let sum = 0;
  // @invariant i >= 0 && sum == i * i
  // @decreases n - i
  for (let i = 0; i < n; i++) {
    sum = sum + 2 * i + 1;
    continue;
  }
  return sum;
}

// @ieee754
// @ensures result == 1
export function once(): number {
  let x = 0;
  // @invariant x == 0 || x == 1
  do {
    x = 1;
    break;
  } while (true);
  return x;
}
