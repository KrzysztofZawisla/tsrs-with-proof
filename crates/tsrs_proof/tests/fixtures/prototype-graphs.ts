// @collections
// @requires isPrototypeNode(child)
// @requires isPrototypeNode(parent)
// @requires prototypeOf(child) === parent
// @requires !Object.hasOwn(child, "value")
// @ensures sameValue(result, parent.value) && child !== parent
// @ensures ("value" in child) === Reflect.has(parent, "value")
export function inherit(child: object, parent: object): unknown {
  return Reflect.get(child, "value");
}

// @collections
// @requires isPrototypeNode(left)
// @requires isPrototypeNode(right)
// @requires isPrototypeNode(shared)
// @requires prototypeOf(left) === shared && prototypeOf(right) === shared
// @requires !Object.hasOwn(left, "x") && !Object.hasOwn(right, "x")
// @requires shared !== Object.prototype
// @ensures result
export function sharedAncestor(left: object, right: object, shared: object, value: unknown): boolean {
  Reflect.set(shared, "x", value);
  const a = Reflect.get(left, "x");
  const b = Reflect.get(right, "x");
  return Object.is(a, value) && Object.is(b, value);
}

// @collections
// @requires isPrototypeNode(root)
// @ensures result
export function noCycle(root: object): boolean {
  const parent = Object.getPrototypeOf(root);
  if (parent === null) return true;
  const next = Object.getPrototypeOf(parent);
  return next !== root;
}

// @collections
// @ensures result
export function permanent(): boolean {
  const t = Object.create(null);
  Object.defineProperty(t, "x", { get() { return 7; } });
  const alias = t;
  const removed = Reflect.deleteProperty(alias, "x");
  const redefined = Reflect.defineProperty(t, "x", { get() { return 8; } });
  const descriptor = Object.getOwnPropertyDescriptor(t, "x");
  try {
    delete alias.x;
    return false;
  } catch (e) {
    const x = t.x;
    return e instanceof TypeError && !removed && !redefined && descriptor!.configurable === false && x === 7;
  }
}

// @collections
// @ensures result
export function protectedTraps(): boolean {
  const t = Object.create(null);
  Object.defineProperty(t, "key", { configurable: false, set(v: unknown) {} });
  const p = new Proxy(t, {
    get() { return 42; },
    has() { return false; },
    deleteProperty() { return true; },
    ownKeys() { return []; }
  });
  try { Reflect.get(p, "key"); return false; } catch (e) { if (!(e instanceof TypeError)) return false; }
  try { Reflect.has(p, "key"); return false; } catch (e) { if (!(e instanceof TypeError)) return false; }
  try { Reflect.deleteProperty(p, "key"); return false; } catch (e) { if (!(e instanceof TypeError)) return false; }
  try { Reflect.ownKeys(p); return false; } catch (e) { return e instanceof TypeError; }
}

interface Bag { items: unknown[] }

// @collections
// @requires isArray(bag.items) && bag.items.length >= 0
// @ensures result
export function changeAtBase(bag: Bag): boolean {
  const fallback = { has() { return false; } };
  const handler: ProxyHandler<Bag> = {
    // @requires isArray(t.items) && t.items.length >= 0
    // @decreases t.items.length
    // @ensures result
    // @ensures trapIs(this, "has", fallback.has)
    has(t, k): boolean {
      if (t.items.length === 0) {
        this.has = fallback.has;
        return true;
      }
      t.items.pop();
      return Reflect.has(p, k);
    }
  };
  const p: Bag = new Proxy(bag, handler);
  const alias = new Proxy(bag, handler);
  const before = Reflect.has(p, "items");
  const after = Reflect.has(alias, "items");
  return before && !after;
}

// @collections
// @ensures result
export function descriptorIdentity(): boolean {
  const x = Object.create(null);
  const source = { read() { return 1; } };
  Object.defineProperty(x, "fixed", { get: source.read, enumerable: true });
  const retained = Reflect.defineProperty(x, "fixed", { get: source.read });
  const p = new Proxy(x, {
    getOwnPropertyDescriptor(t, k) { return Reflect.getOwnPropertyDescriptor(t, k); }
  });
  const a = Reflect.getOwnPropertyDescriptor(x, "fixed");
  const b = Reflect.getOwnPropertyDescriptor(p, "fixed");
  return retained && a !== b && a!.get === b!.get && b!.enumerable === true && b!.configurable === false;
}

// @collections
// @requires isArray(bag.items) && bag.items.length >= 0
// @ensures result
export function switchDuringDescent(bag: Bag): boolean {
  const next = { get() { return true; } };
  const h: ProxyHandler<Bag> = {
    get() { return false; },
    // @requires isArray(t.items) && t.items.length >= 0
    // @decreases t.items.length
    // @ensures result
    // @ensures trapIs(this, "get", next.get)
    has(t, k): boolean {
      this.get = next.get;
      if (t.items.length === 0) return true;
      t.items.pop();
      return Reflect.has(p, k);
    }
  };
  const p: Bag = new Proxy(bag, h);
  const oldValue = Reflect.get(p, "active");
  const ok = Reflect.has(p, "items");
  const newValue = Reflect.get(p, "active");
  return ok && oldValue === false && newValue === true;
}

// @collections
// @requires isArray(bag.items) && bag.items.length >= 0
// @ensures result
export function removeOnThrow(bag: Bag): boolean {
  const h: ProxyHandler<Bag> = {
    // @requires isArray(t.items) && t.items.length >= 0
    // @decreases t.items.length
    // @ensures false
    // @signals exception === t
    // @signals trapIs(this, "has", undefined)
    has(t, k): boolean {
      if (t.items.length === 0) {
        delete this.has;
        throw t;
      }
      t.items.pop();
      return Reflect.has(p, k);
    }
  };
  const p: Bag = new Proxy(bag, h);
  try {
    return Reflect.has(p, "items");
  } catch (e) {
    // @assert trapIs(h, "has", undefined)
    return e === bag;
  }
}
