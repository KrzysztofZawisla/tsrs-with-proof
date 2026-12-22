interface Link { next: Link; payload: unknown }

// @collections
// @modifies dst.payload
// @ensures result === dst && dst.payload === dst
export function writeLink(dst: Link): Link {
  dst.payload = dst;
  return dst;
}

// @collections
// @requires isRecord(root.next)
// @reads root.next
// @modifies root.next.payload
// @preserves root.next
// @ensures result === root.next && result.payload === result
export function nested(root: Link): Link {
  return writeLink(root.next);
}

// @collections
// @requires isIndex(i) && asIndex(i) < a.length
// @modifies a[i]
// @reads a[i]
// @ensures result === a
export function element(a: unknown[], i: number): unknown {
  a[i] = a;
  return a[i];
}

// @collections
// @modifies m, s
// @reads m, s
// @ensures result && m.get(k) === s && s.has(k)
export function collections(m: Map<object, unknown>, s: Set<object>, k: object): boolean {
  m.set(k, s);
  s.add(k);
  return m.get(k) === s && s.has(k);
}

// @nonlinear
export function maximum(a: number, b: number): number {
  if (a > b) return a;
  return b;
}

// @ieee754
export function flag(a: boolean): boolean {
  return a;
}

// @ensures result == 1234
export async function assimilate(): Promise<number> {
  let trace = 0;
  Promise.resolve({
    then(resolve: any, reject: any) {
      trace = trace * 10 + 1;
      resolve({ then(done: any) { trace = trace * 10 + 3; done(0); } });
      reject(1);
      throw 9;
    }
  } as any).then(() => { trace = trace * 10 + 4; });
  await 0;
  trace = trace * 10 + 2;
  await 0;
  await 0;
  return trace;
}

// @ensures result == 12
export async function rejectedThenable(): Promise<number> {
  let trace = 0;
  Promise.resolve({ then(done: any) { throw 7; } } as any)
    .catch(() => { trace = trace * 10 + 2; });
  await 0;
  trace = 1;
  await 0;
  return trace;
}

// @nonlinear
// @total
export function down(n: number): number {
  while (n > 0) { n = n - 1; }
  return n;
}

// @collections
// @requires isDataKey(k)
// @reads r[k]
// @modifies r[k]
// @ensures result === r
export function keyed(r: { [key: symbol]: unknown }, k: symbol): unknown {
  r[k] = r;
  return r[k];
}
