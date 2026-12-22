interface Bag { items: unknown[]; x: unknown; y: unknown }

// @collections
// @requires functionSource(field, "x")
// @ensures result
export function generated(t: Bag, field: string): boolean {
  const read = new Function("t", "return t." + field + ";");
  const other = Function("t", "return t.x;");
  const h: ProxyHandler<Bag> = { get: read as (t: Bag) => unknown };
  const proxy = new Proxy(t, h);
  const a = proxy.x;
  h.get = new Function("t", "throw t;") as (t: Bag) => unknown;
  try {
    const b = proxy.x;
    return false;
  } catch (e) {
    return Object.is(a, t.x) && read !== other && e === t;
  }
}

// @collections
// @requires isArray(bag.items) && bag.items.length >= 0
// @ensures result && sameValue(bag.y, old(bag.y))
export function chained(bag: Bag): boolean {
  const h: ProxyHandler<Bag> = {
    // @ensures externalStores(t, "x", t)
    // @ensures result === t
    get(t, k, r) { t.x = t; return t; },
    // @requires isArray(t.items) && t.items.length >= 0
    // @decreases t.items.length
    // @ensures result
    // @ensures freshTrap(this, "get")
    // @ensures sameValue(t.y, old(t.y))
    has(t, k): boolean {
      const previous = this.get;
      this.get = (t, k, r) => {
        t.x = false;
        const v = previous!(t, k, r);
        t.x = v;
        return v;
      };
      if (t.items.length === 0) return true;
      t.items.pop();
      return Reflect.has(p, k);
    }
  };
  const p: Bag = new Proxy(bag, h);
  const ok = Reflect.has(p, "items");
  const v = Reflect.get(p, "x");
  return ok && v === bag && bag.x === bag;
}

// @collections
// @requires isSymbol(key)
// @ensures result
export function fieldTable(t: Bag, key: symbol, token: object): boolean {
  const handler = Object.create(null);
  const alias = handler;
  const p = new Proxy(t, handler);
  alias[key] = () => token;
  const saved = handler[key];
  // @assert hasHandlerField(handler, key) && handlerField(handler, key) === saved
  const other = Symbol();
  alias[other] = () => t;
  const invoked = saved();
  const direct = alias[other]();
  const copy = alias[key];
  const next = handler[other];
  const v = p.x;
  return invoked === token && direct === t && saved === copy && saved !== next && Object.is(v, t.x);
}

// @collections
// @requires isMutablePrototypeNode(h)
// @requires isSymbol(key)
// @requires prototypeOf(h) === null
// @requires Reflect.get(h, "get") === undefined
// @ensures result && hasHandlerField(h, key) && handlerField(h, key) === t
export function openTable(t: Bag, h: ProxyHandler<Bag>, key: symbol): boolean {
  const p = new Proxy(t, h);
  const ok = Reflect.set(h, key, t);
  const a = p.x;
  return ok && Object.is(a, t.x);
}

// @collections
// @requires isArray(bag.items) && bag.items.length >= 0
// @ensures result
export function growing(bag: Bag): boolean {
  const h: ProxyHandler<Bag> & { [k: symbol]: () => object } = {
    // @requires isArray(t.items) && t.items.length >= 0
    // @decreases t.items.length
    // @ensures result
    has(t, k): boolean {
      const field = Symbol();
      this[field] = () => t;
      const saved = this[field];
      const value = saved();
      // @assert value === t
      // @assert handlerField(this, field) === saved && hasHandlerField(this, field)
      if (t.items.length === 0) return true;
      t.items.pop();
      return Reflect.has(p, k);
    }
  };
  const p: Bag = new Proxy(bag, h);
  return Reflect.has(p, "items");
}

// @collections
// @requires isArray(bag.items) && bag.items.length >= 0
// @ensures result
export function unwindChain(bag: Bag): boolean {
  const h: ProxyHandler<Bag> = {
    // @ensures false
    // @signals externalStores(t, "x", t)
    // @signals exception === t
    get(t, k, r) { t.x = t; throw t; },
    // @requires isArray(t.items) && t.items.length >= 0
    // @decreases t.items.length
    // @ensures result
    // @ensures freshTrap(this, "get")
    has(t, k): boolean {
      const previous = this.get;
      this.get = (t, k, r) => {
        try {
          return previous!(t, k, r);
        } catch (e) {
          t.x = e;
          throw e;
        }
      };
      if (t.items.length === 0) return true;
      t.items.pop();
      return Reflect.has(p, k);
    }
  };
  const p: Bag = new Proxy(bag, h);
  const ok = Reflect.has(p, "items");
  try {
    const v = p.x;
    return false;
  } catch (e) {
    return ok && e === bag && bag.x === bag;
  }
}

// @collections
// @requires isIdentifierKey(field)
// @ensures sameValue(result, t[field])
export function computed(t: Bag, field: string): unknown {
  const fn = new Function("t", "return t." + field);
  return fn(t);
}

// @collections
// @requires isArray(bag.items) && bag.items.length >= 0
// @requires isIdentifierKey(field)
// @ensures sameValue(result, old(bag[field]))
export function regenerated(bag: Bag, field: string): unknown {
  const h: ProxyHandler<Bag> = {
    get() { return false; },
    // @requires isArray(t.items) && t.items.length >= 0
    // @requires isIdentifierKey(field)
    // @decreases t.items.length
    // @ensures result
    // @ensures freshTrap(this, "get")
    // @ensures sameValue(t[field], old(t[field]))
    has(t, k): boolean {
      const before = this.get;
      this.get = new Function("t", "return t." + field) as (t: Bag) => unknown;
      const after = this.get;
      // @assert before !== after
      if (t.items.length === 0) return true;
      t.items.pop();
      return Reflect.has(p, k);
    }
  };
  const p: Bag = new Proxy(bag, h);
  Reflect.has(p, "items");
  return p.x;
}

// @collections
// @requires isArray(bag.items) && bag.items.length >= 0
// @ensures result
export function tailChain(bag: Bag): boolean {
  const h: ProxyHandler<Bag> = {
    get(t) { t.x = t; return t; },
    // @requires isArray(t.items) && t.items.length >= 0
    // @decreases t.items.length
    // @ensures result
    // @ensures freshTrap(this, "get")
    has(t, k): boolean {
      const previous = this.get;
      this.get = (t, k, r) => previous!(t, k, r);
      if (t.items.length === 0) return true;
      t.items.pop();
      return Reflect.has(p, k);
    }
  };
  const p: Bag = new Proxy(bag, h);
  const ok = Reflect.has(p, "items");
  const v = p.x;
  return ok && v === bag && bag.x === bag;
}

// @collections
// @ensures result === value && t.x === value && sameValue(t.y, old(t.y))
export function generatedWrite(t: Bag, value: object): object {
  const write = Function("t", "v", "'use strict'; t.x = v; return t.x;");
  return write(t, value);
}
