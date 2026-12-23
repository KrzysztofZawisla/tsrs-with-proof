declare function queueMicrotask(task: () => void): void;

class Counter {
  closed = false;
  readonly limit: number;
  constructor(limit: number) { this.limit = limit; }
  [Symbol.iterator]() {
    let i = 0;
    return {
      next: () => ({ done: i >= this.limit, value: ++i }),
      return: () => { this.closed = true; return { done: true, value: 0 }; }
    };
  }
  async *[Symbol.asyncIterator]() {
    try {
      for (const n of this) yield await Promise.resolve(n);
    } finally { this.closed = true; }
  }
}

// @requires n >= 2
// @ensures result == 6
function iterators(n: number): number {
  const values = new Counter(n);
  let sum = 0;
  for (const i of values) {
    sum += i;
    if (i === 2) break;
  }
  return values.closed ? sum * 2 : 0;
}

// @ensures result == 3
async function asyncCleanup(): Promise<number> {
  const values = new Counter(10);
  let sum = 0;
  for await (const i of values) {
    sum += i;
    if (i === 2) break;
  }
  return values.closed ? sum : 0;
}

// @ensures result == 1234
async function interleave(): Promise<number> {
  let trace = 0;
  const a = new Promise<number>(resolve => {
    queueMicrotask(() => { trace = trace * 10 + 1; resolve(0); });
  });
  const b = Promise.resolve().then(() => { trace = trace * 10 + 2; });
  const c = a.then(() => { trace = trace * 10 + 3; });
  await Promise.all([b, c]);
  return trace * 10 + 4;
}
