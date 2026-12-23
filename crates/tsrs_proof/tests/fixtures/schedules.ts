interface Tasks {
  post(source: string, callback: () => void): void;
  microtask(callback: () => void): void;
  drain(): void;
  on(source: string, callback: () => void): void;
  run(): void;
}
interface Cell { current: unknown }

// @collections
// @schedule tasks
// @reads cell.current
// @modifies cell.current
// @ensures result === first || result === second
// @ensures cell.current === result
export function race(tasks: Tasks, cell: Cell, first: object, second: object): unknown {
  tasks.post("left", () => { cell.current = first; });
  tasks.post("right", () => { cell.current = second; });
  tasks.drain();
  return cell.current;
}

// @collections
// @schedule tasks
// @ensures result
export function priority(tasks: Tasks, cell: Cell): boolean {
  let recorded = false;
  tasks.post("io", () => {
    cell.current = cell;
    tasks.microtask(() => { recorded = cell.current === cell; });
  });
  tasks.post("io", () => { cell.current = null; });
  tasks.drain();
  return recorded && cell.current === null;
}

// @collections
// @schedule tasks
// @ensures result === a || result === b
export function arbitraryEvents(tasks: Tasks, cell: Cell, a: object, b: object): unknown {
  cell.current = a;
  tasks.on("first", () => { cell.current = a; });
  tasks.on("second", () => { cell.current = b; });
  // @invariant cell.current === a || cell.current === b
  tasks.run();
  return cell.current;
}

// @collections
// @ensures result && cell.current === cell
export async function boundary(input: PromiseLike<unknown>, cell: Cell): Promise<boolean> {
  const alias = cell;
  try {
    await input;
    cell.current = alias;
  } catch (reason) {
    alias.current = cell;
  }
  return cell === alias;
}

// @collections
// @schedule tasks
// @ensures cell.current === result
export function fanOut(tasks: Tasks, cell: Cell, a: object, b: object): unknown {
  let last: unknown = null;
  tasks.post("left", () => {
    last = a;
    tasks.post("sink", () => { cell.current = a; });
  });
  tasks.post("right", () => {
    last = b;
    tasks.post("sink", () => { cell.current = b; });
  });
  tasks.drain();
  return last;
}

// @collections
// @ensures result
export async function twoTurns(x: PromiseLike<unknown>, y: PromiseLike<unknown>, a: object): Promise<boolean> {
  const saved = a;
  try {
    await x;
    await y;
  } catch (reason) {
    return saved === a;
  }
  return saved === a;
}

// @collections
// @schedule tasks
// @ensures result === a || result === b
export function capturedEvents(tasks: Tasks, a: object, b: object): unknown {
  let selected: unknown = a;
  tasks.on("first", () => { selected = a; });
  tasks.on("second", () => { selected = b; });
  // @invariant selected === a || selected === b
  tasks.run();
  return selected;
}

// @collections
// @ensures result
// @signals exception === marker
export async function normalize(input: PromiseLike<unknown>, marker: object): Promise<boolean> {
  try {
    await input;
  } catch (reason) {
    throw marker;
  }
  return true;
}
