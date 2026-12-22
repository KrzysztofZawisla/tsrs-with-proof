interface Link { value: number; next: Link | null }

// @heap
// @ensures result == 9
export function cycle(): number {
  let a: Link = { value: 1, next: null };
  const b: Link = { value: 2, next: a };
  a.next = b;
  const saved = a;
  a = { value: 4, next: saved };
  b.next!.value = 9;
  return a !== saved && a.next === saved && saved.next!.next === saved ? saved.value : 0;
}

// @heap
// @ensures (flag => result == 5) && (!flag => result == 1)
export function select(flag: boolean): number {
  const a: Link = { value: 1, next: null };
  const b: Link = { value: 2, next: null };
  let target = b;
  if (flag) target = a;
  target.next = target;
  target.next!.value = 5;
  return a.value;
}

// @heap
// @ensures result == 7
export function nested(): number {
  const a: Link = { value: 1, next: { value: 7, next: null } };
  return a.next!.value;
}

// @heap
// @ensures result == 8
export function choose(flag: boolean): number {
  const a: Link = { value: 1, next: null };
  const b: Link = { value: 2, next: null };
  const selected = flag ? a : b;
  selected.next = selected;
  selected.value = 8;
  return selected.next!.value;
}

interface Root { head: Link; active: boolean }

// @heap
// @ensures result == 6
export function mixed(): number {
  const root: Root = { head: { value: 3, next: null }, active: true };
  const oldHead = root.head;
  root.head = { value: 6, next: oldHead };
  oldHead.next = root.head;
  return root.active ? oldHead.next!.value : 0;
}
