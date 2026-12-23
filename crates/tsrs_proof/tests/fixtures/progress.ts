interface Jobs {
  post(source: string, callback: () => void): void;
  microtask(callback: () => void): void;
  drain(): void;
  on(source: string, callback: () => void): void;
  untilSettled(): void;
  resolveWhen(condition: boolean, value: boolean): void;
  rejectWhen(condition: boolean): void;
  result(): Promise<boolean>;
}

// @collections infer
export function emptyLoop(items: unknown[]): unknown[] {
  while (items.length > 0) { items.pop(); }
  return items;
}

// @collections infer
export function emptyCalls(a: unknown[]): unknown[] {
  if (a.length === 0) return a;
  a.pop();
  return emptyCalls(a);
}

// @collections infer
export function linkGraph(a: { next: unknown }, b: object): object {
  a.next = b;
  return a;
}

// @collections infer
export function remember(m: Map<object, object>, k: object, v: object): object {
  m.set(k, v);
  return m;
}

// @collections
// @schedule q
// @total
// @ensures result === accept
// @signals !accept && exception === null
export function decide(q: Jobs, accept: boolean): Promise<boolean> {
  q.post("left", () => { q.resolveWhen(accept, true); });
  q.post("right", () => {
    q.microtask(() => { q.rejectWhen(!accept); });
  });
  q.drain();
  return q.result();
}

// @collections
// @schedule q
// @total
// @ensures result
export function firstWins(q: Jobs): Promise<boolean> {
  q.post("a", () => { q.resolveWhen(true, true); });
  q.post("a", () => { q.rejectWhen(true); });
  q.drain();
  return q.result();
}

// @collections
// @schedule q
// @total
// @ensures result && pending.length === 0
export function consume(q: Jobs, pending: unknown[]): Promise<boolean> {
  q.on("fast", () => {
    pending.pop();
    q.resolveWhen(pending.length === 0, true);
  });
  q.on("slow", () => {
    q.resolveWhen(pending.length === 0, true);
    pending.pop();
  });
  // @decreases pending.length
  q.untilSettled();
  return q.result();
}
