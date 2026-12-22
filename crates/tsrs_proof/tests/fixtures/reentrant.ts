interface Table { [key: symbol]: unknown; touched: boolean }

// @collections
// @ensures result === disable && target.touched === !disable
export function revocation(target: Table, disable: boolean): boolean {
  const h = Proxy.revocable(target, {
    get(t, k) { t.touched = true; return Reflect.get(t, k); }
  });
  const {proxy: p, revoke} = h;
  const alias = p;
  target.touched = false;
  if (disable) {
    revoke();
    h.revoke();
  }
  // @assert isRevoked(alias) === disable && p === alias && p !== target
  try {
    h.proxy.touched;
    return false;
  } catch {
    return true;
  }
}

// @collections
// @ensures sameValue(target[a], value) && sameValue(result, value)
// @ensures a === b || sameValue(target[b], old(target[b]))
export function symbolicKeys(target: Table, a: symbol, b: symbol, value: unknown): unknown {
  const p = new Proxy(target, {
    get(t, k) { return Reflect.get(t, k); },
    set(t, k, v) { return Reflect.set(t, k, v); }
  });
  p[a] = value;
  return p[a];
}

// @collections
// @ensures result
export function symbolIdentity(name: string, input: symbol): boolean {
  const x: symbol = Symbol(name);
  const y: symbol = Symbol(name);
  const reg: symbol = Symbol.for(name);
  const again: symbol = Symbol.for(name);
  const p = new Proxy({}, {
    ownKeys() {
      const first = Symbol("id");
      const second = Symbol("id");
      return [first, second, Symbol.iterator];
    }
  });
  const keys = Reflect.ownKeys(p);
  return x !== y && x !== input && reg === again && reg !== x && keys[0] !== keys[1] && keys[2] === Symbol.iterator;
}

// @collections
// @ensures result && target.touched === true
export function reenter(target: Table): boolean {
  const p = new Proxy(target, {
    get(t, k, receiver) {
      if (t.touched === true) return true;
      t.touched = true;
      return Reflect.get(receiver, k);
    }
  });
  return p.touched;
}

// @collections
// @ensures a.length === 0
export function nestedArrays(a: unknown[]): void {
  // @invariant cursor === 0 || a.length === 0
  for (const x of a) {
    // @invariant cursor === 0 || a.length === 0
    for (const y of a) {
      a.length = 0;
      continue;
    }
  }
}

// @collections
// @ensures forallValue(k, !s.has(k))
export function nestedSet(s: Set<unknown>): void {
  // @invariant forallValue(k, !visited(k))
  s.forEach((v, k, alias) => {
    // @invariant forallValue(j, !visited(j))
    for (const item of alias) {
      s.delete(item);
    }
  });
}

// @collections
// @requires isArray(box.items) && box.items.length >= 0
// @ensures isArray(box.items) && box.items.length === 0 && result
export function drainTrap(box: { items: unknown[], done: boolean }): boolean {
  const p = new Proxy(box, {
    // @requires isArray(t.items) && t.items.length >= 0
    // @decreases t.items.length
    // @ensures isArray(t.items) && t.items.length === 0 && result
    get(t, k, receiver) {
      if (t.items.length === 0) return true;
      t.items.pop();
      return Reflect.get(receiver, k);
    }
  });
  return p.done;
}

// @collections
// @ensures forallValue(k, !m.has(k))
export function nestedMap(m: Map<unknown, unknown>): void {
  // @invariant forallValue(k, !visited(k))
  m.forEach((v, k, alias) => {
    // @invariant forallValue(j, !visited(j))
    for (const [key, value] of alias) {
      m.clear();
      return;
    }
  });
}

// @collections
// @ensures result && target.touched === true
export function mutual(target: Table): boolean {
  const p = new Proxy(target, {
    get(t, k, r) {
      if (t.touched === true) return true;
      return Reflect.set(r, k, true);
    },
    set(t, k, v, r) {
      t.touched = true;
      return Reflect.get(r, k);
    }
  });
  return p.touched;
}
