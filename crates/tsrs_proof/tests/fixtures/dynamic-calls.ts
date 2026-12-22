interface Bag { items: unknown[]; x: unknown }

// @collections
// @requires isArray(bag.items) && bag.items.length >= 0
// @ensures result
export function transformed(bag: Bag): boolean {
  const h: ProxyHandler<Bag> = {
    // @requires isString(k)
    // @ensures result === k
    get(t, k, r) { return k; },
    // @requires isArray(t.items) && t.items.length >= 0
    // @decreases t.items.length
    // @ensures result
    // @ensures freshTrap(this, "get")
    has(t, k): boolean {
      const previous = this.get;
      this.get =
        // @requires isString(label)
        // @ensures result === obj
        (obj, label, receiver) => {
          const v = previous!(obj, "inside", obj);
          // @assert v === "inside" || v === obj
          return obj;
        };
      if (t.items.length === 0) return true;
      t.items.pop();
      return Reflect.has(p, k);
    }
  };
  const p: Bag = new Proxy(bag, h);
  const ok = Reflect.has(p, "items");
  const value = p.x;
  return ok && value === bag;
}

// @collections
// @requires isArray(bag.items) && bag.items.length >= 0
// @ensures result
export function cyclic(bag: Bag): boolean {
  const h: ProxyHandler<Bag> = {
    get() { return false; },
    // @requires isArray(t.items) && t.items.length >= 0
    // @decreases 1
    // @ensures result && isArray(t.items) && t.items.length >= 0
    // @ensures freshTrap(this, "get")
    // @ensures trapCapture(this, "get", "previous") === this.get
    has(t, k): boolean {
      let previous = this.get;
      this.get =
        // @requires isArray(t.items) && t.items.length >= 0
        // @decreases t.items.length
        // @ensures result === t
        (t, key, receiver) => {
          if (t.items.length === 0) return t;
          t.items.pop();
          return previous!(t, "next", t);
        };
      previous = this.get;
      return true;
    }
  };
  const p: Bag = new Proxy(bag, h);
  const ok = Reflect.has(p, "items");
  const value = p.x;
  return ok && value === bag;
}

// @collections
// @requires functionSource(source, "cell = other; t.x = cell; cell")
// @ensures result === other && t.x === other
export function lexical(t: Bag, other: object, source: string): unknown {
  let cell: unknown = t;
  const h: ProxyHandler<Bag> = { get() { return cell; } };
  const proxy = new Proxy(t, h);
  const value = eval(source);
  // @assert value === other
  return proxy.x;
}

// @collections
// @ensures result
export function evalThrow(t: Bag): boolean {
  try {
    eval("t.x = t; throw t;");
    return false;
  } catch (e) {
    return e === t && t.x === t;
  }
}

// @collections
// @ensures result === t
export function nonString(t: Bag): unknown {
  return eval(t as any);
}

// @collections
// @requires opaqueCode(source)
// @ensures result
export function unknownEval(source: string): boolean {
  try {
    eval(source);
  } catch (e) {
    return true;
  }
  return true;
}

// @collections
// @requires opaqueCode(source)
// @ensures result
export function unknownFunction(source: string, t: Bag): boolean {
  const alias = t;
  try {
    const fn = new Function("t", source);
    fn(t);
  } catch (e) {
    return alias === t;
  }
  return alias === t;
}

// @collections
// @requires isNumber(x)
// @ensures sameValue(result, x * 2 + 1)
export function arithmetic(x: number): unknown {
  const empty = Function();
  const nothing = empty();
  // @assert nothing === undefined
  const f = new Function("x", "return (x * 2) + 1;");
  return f(x);
}

// @collections
// @requires isArray(bag.items) && bag.items.length >= 0
// @ensures result
export function mutual(bag: Bag): boolean {
  const h: ProxyHandler<Bag> = {
    has() { return false; },
    deleteProperty() { return true; },
    // @requires isArray(t.items) && t.items.length >= 0
    // @decreases 1
    // @ensures result && isArray(t.items) && t.items.length >= 0
    // @ensures freshTrap(this, "has")
    // @ensures freshTrap(this, "deleteProperty")
    // @ensures trapCapture(this, "has", "remove") === this.deleteProperty
    // @ensures trapCapture(this, "deleteProperty", "check") === this.has
    get(t): boolean {
      let remove = this.deleteProperty;
      let check = this.has;
      this.has =
        // @requires isArray(t.items) && t.items.length >= 0
        // @decreases t.items.length
        // @ensures result === true
        (t, key) => {
          if (t.items.length === 0) return true;
          t.items.pop();
          const answer = remove!(t, "next");
          return !answer;
        };
      this.deleteProperty =
        // @requires isArray(obj.items) && obj.items.length >= 0
        // @decreases obj.items.length
        // @ensures result === false
        (obj, key) => {
          if (obj.items.length === 0) return false;
          obj.items.pop();
          const answer = check!(obj, key);
          return !answer;
        };
      remove = this.deleteProperty;
      check = this.has;
      return true;
    }
  };
  const p: Bag = new Proxy(bag, h);
  const ready = p.x;
  const ok = Reflect.has(p, "items");
  return ready === true && ok;
}
