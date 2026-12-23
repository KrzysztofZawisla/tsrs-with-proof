interface Bag { items: unknown[] }

// @collections
// @requires isArray(bag.items) && bag.items.length >= 0
// @ensures result
export function multi(bag: Bag, token: object): boolean {
  let shared: unknown = bag;
  const h: ProxyHandler<Bag> = {
    // @requires isArray(t.items) && t.items.length >= 0
    // @decreases t.items.length
    // @ensures result
    // @ensures freshTrap(this, "get", 2)
    // @ensures freshTrap(this, "set")
    // @ensures shared === t
    has(t, k): boolean {
      this.get = () => false;
      const first = this.get;
      this.get = () => shared;
      this.set = (_target, _key, value) => { shared = value; return true; };
      const last = this.get;
      // @assert first !== last
      shared = t;
      if (t.items.length === 0) return true;
      t.items.pop();
      return Reflect.has(p, k);
    }
  };
  const p: Bag = new Proxy(bag, h);
  const ok = Reflect.has(p, "items");
  const a = Reflect.get(p, "active");
  const set = Reflect.set(p, "active", token);
  const b = Reflect.get(p, "active");
  return ok && set && a === bag && b === token && shared === token;
}

// @collections
// @ensures result
export function sharedAccessor(first: object, second: object): boolean {
  let current = first;
  const o = {
    get value() { return current; },
    set value(v: object) { current = v; throw v; }
  };
  current = second;
  const a = o.value;
  try {
    o.value = first;
    return false;
  } catch (e) {
    const b = o.value;
    return a === second && b === first && current === first && e === first;
  }
}

// @collections
// @requires isExternalHandler(h)
// @requires externalReadsOnly(h, "get")
// @requires externalReturns(h, "get", token)
// @ensures result === token && sameValue(t.x, old(t.x))
export function framedGet(t: { x: unknown }, h: ProxyHandler<{ x: unknown }>, token: object): unknown {
  const alias = h;
  const p = new Proxy(t, alias);
  return p.x;
}

interface Pair { x: unknown; y: unknown }

// @collections
// @requires isExternalAccessor(read)
// @requires externalStores(read, "get", t, "x", token)
// @requires externalThrows(read, "get", token)
// @ensures result && sameValue(t.y, old(t.y))
export function framedThrow(t: Pair, read: () => unknown, token: object): boolean {
  const alias = t;
  const o = Object.create(null);
  Object.defineProperty(o, "x", { get: read });
  try {
    const v = o.x;
    return false;
  } catch (e) {
    return alias.x === token && e === token;
  }
}

// @collections
// @requires isExternalObject(o)
// @requires externalWrites(o, "set", a, "x", b, "x")
// @requires externalNoThrow(o, "set")
// @ensures sameValue(a.y, old(a.y)) && sameValue(b.y, old(b.y))
export function framedWrite(o: object, a: Pair, b: Pair): boolean {
  return Reflect.set(o, "key", a);
}

// @collections
// @requires isArray(bag.items) && bag.items.length >= 0
// @ensures result
export function branchSites(bag: Bag, fail: boolean): boolean {
  const h: ProxyHandler<Bag> = {
    // @requires isArray(t.items) && t.items.length >= 0
    // @decreases t.items.length
    // @ensures result && !fail
    // @ensures freshTrap(this, "get", 2)
    // @signals fail && exception === t
    // @signals freshTrap(this, "get", 1)
    has(t, k): boolean {
      if (t.items.length === 0) {
        if (fail) {
          this.get = () => false;
          throw t;
        }
        this.get = () => true;
        return true;
      }
      t.items.pop();
      return Reflect.has(p, k);
    }
  };
  const p: Bag = new Proxy(bag, h);
  try {
    const ok = Reflect.has(p, "items");
    const v = Reflect.get(p, "active");
    return ok && !fail && v === true;
  } catch (e) {
    const v = Reflect.get(p, "active");
    return fail && e === bag && v === false;
  }
}

// @collections
// @ensures result
export function joinedCell(t: { x: object }, first: object, second: object, flag: boolean): boolean {
  let selected = first;
  const p = new Proxy(t, {
    get() { return selected; },
    set() {
      if (flag) {
        selected = second;
        return true;
      }
      selected = first;
      return true;
    }
  });
  const ok = Reflect.set(p, "x", t);
  const observed = p.x;
  selected = t;
  const later = p.x;
  if (flag) return ok && observed === second && later === t;
  return ok && observed === first && later === t;
}
