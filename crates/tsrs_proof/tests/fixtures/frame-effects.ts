interface Bag { items: unknown[] }

// @collections
// @requires isArray(bag.items) && bag.items.length >= 0
// @ensures result
export function escapeFrame(bag: Bag, token: object): boolean {
  const h: ProxyHandler<Bag> = {
    // @requires isArray(t.items) && t.items.length >= 0
    // @decreases t.items.length
    // @ensures result
    // @ensures freshTrap(this, "get")
    // @ensures freshTrap(this, "set")
    // @ensures trapCapture(this, "get", "cell") === t
    has(t, k): boolean {
      let cell: unknown = t;
      this.get = () => cell;
      this.set = (_t, _k, v) => { cell = v; return true; };
      if (t.items.length === 0) return true;
      const saved = this.get;
      t.items.pop();
      const ok = Reflect.has(p, k);
      cell = false;
      const current = this.get;
      return ok && saved !== current;
    }
  };
  const p: Bag = new Proxy(bag, h);
  const ok = Reflect.has(p, "items");
  const first = Reflect.get(p, "active");
  const set = Reflect.set(p, "active", token);
  const second = Reflect.get(p, "active");
  return ok && set && first === bag && second === token;
}

// @collections
// @requires isArray(bag.items) && bag.items.length >= 0
// @ensures result
export function escapedThrow(bag: Bag): boolean {
  const h: ProxyHandler<Bag> = {
    // @requires isArray(t.items) && t.items.length >= 0
    // @decreases t.items.length
    // @ensures false
    // @signals exception === t
    // @signals freshTrap(this, "get")
    // @signals trapCapture(this, "get", "saved") === t
    has(t, k): boolean {
      const saved = t;
      this.get = () => saved;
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
    return e === bag && value === e;
  }
}

interface Pair { x: unknown; y: unknown }

// @collections
// @ensures externalStores(target, "x", target)
// @ensures result === target
export function checkedGet(target: Pair): object {
  target.x = target;
  return target;
}

// @collections
// @ensures false
// @signals externalWrites(target, "x")
// @signals exception === target
export function checkedFailure(target: Pair): never {
  target.x = target;
  throw target;
}

// @collections
// @ensures externalReadsOnly()
// @ensures result
export function checkedRead(): boolean {
  return true;
}

// @collections
// @ensures result && sameValue(t.y, old(t.y))
export function verifyCallbacks(t: Pair): boolean {
  const h: ProxyHandler<Pair> = { get: checkedGet };
  const proxy = new Proxy(t, h);
  const a = proxy.x;
  const obj = Object.create(null);
  Object.defineProperty(obj, "active", { get: checkedRead });
  const active = obj.active;
  const other: ProxyHandler<Pair> = { get: checkedFailure };
  const failing = new Proxy(t, other);
  try {
    const b = failing.x;
    return false;
  } catch (e) {
    return active === true && a === t && e === t && t.x === t;
  }
}

// @collections
// @requires isArray(bag.items) && bag.items.length >= 0
// @ensures result
export function separateFrames(bag: Bag, token: object): boolean {
  const h: ProxyHandler<Bag> = {
    // @requires isArray(t.items) && t.items.length >= 0
    // @decreases t.items.length
    // @ensures result
    // @ensures freshTrap(this, "get", 1, 1)
    // @ensures freshTrap(this, "set", 1, 2)
    // @ensures trapCapture(this, "get", "cell") === t
    has(t, k): boolean {
      if (t.items.length === 0) {
        const cell = t;
        this.get = () => cell;
      } else {
        t.items.pop();
        const ok = Reflect.has(p, k);
      }
      let cell: unknown = t;
      this.set = (_t, _k, v) => { cell = v; return true; };
      return true;
    }
  };
  const p: Bag = new Proxy(bag, h);
  const ok = Reflect.has(p, "items");
  const set = Reflect.set(p, "active", token);
  const value = Reflect.get(p, "active");
  return ok && set && value === bag;
}

// @collections
// @requires isArray(bag.items) && bag.items.length >= 0
// @ensures result
export function history(bag: Bag): boolean {
  const h: ProxyHandler<Bag> = {
    get() { return null; },
    // @requires isArray(t.items) && t.items.length >= 0
    // @decreases t.items.length
    // @ensures result
    // @ensures freshTrap(this, "get")
    // @ensures trapCapture(this, "get", "previous") !== this.get
    has(t, k): boolean {
      const previous = this.get;
      this.get = () => previous;
      if (t.items.length === 0) return true;
      t.items.pop();
      return Reflect.has(p, k);
    }
  };
  const p: Bag = new Proxy(bag, h);
  const ok = Reflect.has(p, "items");
  const current = h.get;
  const older = Reflect.get(p, "active");
  return ok && older !== current;
}
