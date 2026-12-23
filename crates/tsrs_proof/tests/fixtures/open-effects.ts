// @collections
// @requires isMutablePrototypeNode(x)
// @requires isPrototypeNode(p)
// @requires !onPrototypeChain(p, x)
// @requires !Object.hasOwn(x, "value")
// @ensures prototypeOf(x) === p && sameValue(result, p.value)
export function relink(x: object, p: object): unknown {
  const alias = x;
  Object.setPrototypeOf(alias, p);
  return Reflect.get(x, "value");
}

// @collections
// @requires isMutablePrototypeNode(x)
// @requires isPrototypeNode(child)
// @requires prototypeOf(child) === x
// @ensures result && prototypeOf(x) === old(prototypeOf(x))
export function rejectCycle(x: object, child: object): boolean {
  const ok = Reflect.setPrototypeOf(x, child);
  try {
    Object.setPrototypeOf(x, child);
    return false;
  } catch (e) {
    return !ok && e instanceof TypeError;
  }
}

// @collections
// @requires isExternalHandler(h)
// @ensures result
export function unknownTrap(t: { x: unknown }, h: ProxyHandler<{ x: unknown }>): boolean {
  const alias = t;
  const p = new Proxy(t, h);
  try {
    const value = p.x;
    return t === alias;
  } catch (e) {
    return alias === t;
  }
}

// @collections
// @requires isExternalAccessor(read)
// @ensures result
export function unknownGetter(read: () => unknown): boolean {
  const t = Object.create(null);
  Object.defineProperty(t, "x", { get: read });
  const alias = t;
  try {
    const value = alias.x;
    return t === alias;
  } catch (e) {
    return alias === t;
  }
}

// @collections
// @requires isExternalObject(o)
// @ensures result === o
export function unknownWrite(o: object): object {
  try {
    Reflect.set(o, "x", o);
  } catch (e) {
    return o;
  }
  return o;
}

interface Bag { items: unknown[] }

// @collections
// @requires isArray(bag.items) && bag.items.length >= 0
// @ensures result
export function install(bag: Bag): boolean {
  const h: ProxyHandler<Bag> = {
    get() { return false; },
    // @requires isArray(t.items) && t.items.length >= 0
    // @decreases t.items.length
    // @ensures result
    // @ensures freshTrap(this, "get")
    has(t, k): boolean {
      const previous = this.get;
      this.get = () => t;
      const current = this.get;
      // @assert previous !== current
      if (t.items.length === 0) return true;
      t.items.pop();
      return Reflect.has(p, k);
    }
  };
  const p: Bag = new Proxy(bag, h);
  const first = h.get;
  const ok = Reflect.has(p, "items");
  const last = h.get;
  const value = Reflect.get(p, "active");
  return ok && first !== last && value === bag;
}

// @collections
// @requires isExternalAccessor(read)
// @ensures result === t
export function trapGetter(t: { x: unknown }, read: () => unknown): object {
  const h = Object.create(null);
  Object.defineProperty(h, "get", { get: read });
  const p = new Proxy(t, h);
  try {
    const value = p.x;
  } catch (e) {
    return t;
  }
  return t;
}

// @collections
// @requires isMutablePrototypeNode(x)
// @ensures result && prototypeOf(x) === null
export function detach(x: object): boolean {
  const alias = x;
  return Reflect.setPrototypeOf(alias, null);
}

// @collections
// @requires isArray(bag.items) && bag.items.length >= 0
// @ensures result
export function installOnThrow(bag: Bag): boolean {
  const h: ProxyHandler<Bag> = {
    // @requires isArray(t.items) && t.items.length >= 0
    // @decreases t.items.length
    // @ensures false
    // @signals exception === t
    // @signals freshTrap(this, "get")
    has(t, k): boolean {
      this.get = () => t;
      if (t.items.length === 0) throw t;
      t.items.pop();
      return Reflect.has(p, k);
    }
  };
  const p: Bag = new Proxy(bag, h);
  try {
    return Reflect.has(p, "items");
  } catch (e) {
    const value = Reflect.get(p, "active");
    return e === bag && value === bag;
  }
}
