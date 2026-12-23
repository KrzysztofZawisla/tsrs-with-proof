interface Link { value: number; next: Link | null | undefined }

// @heap
// @ensures (clear => result == 0) && (!clear => result == old(x))
export function narrowedLink(x: number, clear: boolean): number {
  const leaf: Link = { value: x, next: null };
  const root: Link = { value: 0, next: leaf };
  const alias = root;
  if (root.next != null) {
    if (clear) alias.next = undefined;
    if (root.next === undefined) return 0;
    return root.next.value;
  }
  return 0;
}

// @heap
// @ensures result
export function absent(flag: boolean): boolean {
  const a: Link = { value: 1, next: flag ? null : undefined };
  if (a.next != null) return false;
  return flag ? a.next === null : a.next === undefined;
}
