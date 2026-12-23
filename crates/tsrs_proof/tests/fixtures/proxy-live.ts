interface Cell { value: unknown; items: unknown[] }

// @collections
// @ensures result
export function sharedHandler(t: Cell, v: unknown): boolean {
  const handler: ProxyHandler<Cell> = { get(target, key) { return target; } };
  const alias = handler;
  const a = new Proxy(t, handler);
  const b = new Proxy(t, alias);
  const before = a.value;
  alias.get = (target, key) => v;
  const after = b.value;
  delete handler.get;
  const last = a.value;
  return a !== b && before === t && Object.is(after, v) && Object.is(last, t.value);
}

// @collections
// @ensures sameValue(result, v)
export function inheritedSetter(v: unknown): unknown {
  const base = {
    raw: 0 as unknown,
    get value(): unknown { return this.raw; },
    set value(x: unknown) { this.raw = x; }
  };
  const mid = Object.create(base);
  const child = Object.create(mid);
  const alias = child;
  alias.value = v;
  const original = base.raw;
  // @assert original === 0
  return child.value;
}

// @collections
// @ensures result
export function rewire(a: Cell, b: Cell): boolean {
  const x = Object.create(a);
  const y = Object.create(x);
  const before = y.value;
  const changed = Reflect.setPrototypeOf(x, b);
  const after = y.value;
  const cycle = Reflect.setPrototypeOf(x, y);
  const parent = Object.getPrototypeOf(x);
  Object.setPrototypeOf(x, null);
  const absent = y.value;
  return changed && !cycle && parent === b && absent === undefined
    && Object.is(before, a.value) && Object.is(after, b.value);
}

// @collections
// @ensures sameValue(result, v)
export function viaProxy(v: unknown): unknown {
  const t = Object.create(null);
  Object.defineProperty(t, "value", {
    configurable: true,
    get() { return this.raw; },
    set(x: unknown) { this.raw = x; }
  });
  const p = new Proxy(t, {
    get(target, key, receiver) { return Reflect.get(target, key, receiver); },
    set(target, key, value, receiver) { return Reflect.set(target, key, value, receiver); }
  });
  p.value = v;
  return p.value;
}

// @collections
// @requires isArray(box.items) && box.items.length >= 0
// @ensures result && isArray(box.items) && box.items.length === 0
export function pingPong(box: Cell): boolean {
  const a: Cell = new Proxy(box, {
    // @requires isArray(t.items) && t.items.length >= 0
    // @decreases t.items.length
    // @ensures result && isArray(t.items) && t.items.length === 0
    has(t, k): boolean {
      if (t.items.length === 0) return true;
      t.items.pop();
      return Reflect.has(b, k);
    }
  });
  const b: Cell = new Proxy(box, {
    // @requires isArray(t.items) && t.items.length >= 0
    // @decreases t.items.length
    // @ensures result && isArray(t.items) && t.items.length === 0
    has(t, k): boolean {
      if (t.items.length === 0) return true;
      t.items.pop();
      return Reflect.has(a, k);
    }
  });
  return Reflect.has(a, "value");
}

// @collections
// @ensures result
export function replaceDuringCall(t: Cell): boolean {
  const handler: ProxyHandler<Cell> = {
    get(target, key) {
      this.get = (next, k) => next;
      return true;
    }
  };
  const proxy = new Proxy(t, handler);
  const x = proxy.value;
  const y = proxy.value;
  return x === true && y === t;
}

// @collections
// @ensures result
export function handlerGetter(t: Cell): boolean {
  const handler = {
    get get() {
      return (obj: Cell, key: string | symbol) => obj;
    }
  };
  const p = new Proxy(t, handler);
  return p.value === t;
}

// @collections
// @ensures result
export function setterFailure(token: unknown): boolean {
  const t = { value: 1 };
  Object.defineProperty(t, "value", {
    configurable: true,
    get() { throw token; }
  });
  const denied = Reflect.set(t, "value", 2);
  try {
    t.value;
    return false;
  } catch (e) {
    return !denied && Object.is(e, token);
  }
}

// @collections
// @ensures result
export function cycleError(): boolean {
  const a = Object.create(null);
  const b = Object.create(a);
  try {
    Object.setPrototypeOf(a, b);
    return false;
  } catch (e) {
    const parent = Reflect.getPrototypeOf(a);
    return e instanceof TypeError && parent === null;
  }
}

// @collections
// @requires isDataKey(name)
// @ensures result === (name === "value")
export function symbolicAccessor(name: string): boolean {
  const marker = { touched: false };
  const proto = {
    get value() {
      marker.touched = true;
      return 1;
    }
  };
  const child = Object.create(proto);
  Reflect.get(child, name);
  return marker.touched;
}

// @collections
// @ensures result === swap
export function conditionalSwap(box: Cell, swap: boolean): boolean {
  const h: ProxyHandler<Cell> = { has() { return false; } };
  const p = new Proxy(box, h);
  if (swap) h.has = () => true;
  return "value" in p;
}

// @collections
// @requires isArray(box.items) && box.items.length >= 0
// @ensures result && isArray(box.items) && box.items.length === 0
export function sharedInduction(box: Cell): boolean {
  const handler: ProxyHandler<Cell> = {
    // @requires isArray(t.items) && t.items.length >= 0
    // @decreases t.items.length
    // @ensures result && isArray(t.items) && t.items.length === 0
    has(t, k): boolean {
      if (t.items.length === 0) return true;
      t.items.pop();
      if (k === "left") return Reflect.has(b, "right");
      return Reflect.has(a, "left");
    }
  };
  const a: Cell = new Proxy(box, handler);
  const b: Cell = new Proxy(box, handler);
  return Reflect.has(a, "left");
}
