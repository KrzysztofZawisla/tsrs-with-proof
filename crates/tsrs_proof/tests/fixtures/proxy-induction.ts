// @collections
// @requires isArray(box.items) && box.items.length >= 0
// @ensures result
export function check_get(box: {items: unknown[]}): unknown {
  const h = Proxy.revocable(box, {
    // @requires isArray(t.items) && t.items.length >= 0
    // @decreases t.items.length
    // @ensures result
    get(t, k, r): unknown {
      if (t.items.length === 0) return true;
      t.items.pop();
      return Reflect.get(h.proxy, k);
    }
  });
  return Reflect.get(h.proxy, "x");
}

// @collections
// @requires isArray(box.items) && box.items.length >= 0
// @ensures result
export function check_set(box: {items: unknown[]}): unknown {
  const h = Proxy.revocable(box, {
    // @requires isArray(t.items) && t.items.length >= 0
    // @decreases t.items.length
    // @ensures result
    set(t, k, v, r): boolean {
      if (t.items.length === 0) return true;
      t.items.pop();
      return Reflect.set(h.proxy, k, v);
    }
  });
  return Reflect.set(h.proxy, "x", 1);
}

// @collections
// @requires isArray(box.items) && box.items.length >= 0
// @ensures result
export function check_has(box: {items: unknown[]}): unknown {
  const h = Proxy.revocable(box, {
    // @requires isArray(t.items) && t.items.length >= 0
    // @decreases t.items.length
    // @ensures result
    has(t, k): boolean {
      if (t.items.length === 0) return true;
      t.items.pop();
      return Reflect.has(h.proxy, k);
    }
  });
  return Reflect.has(h.proxy, "x");
}

// @collections
// @requires isArray(box.items) && box.items.length >= 0
// @ensures result
export function check_deleteProperty(box: {items: unknown[]}): unknown {
  const h = Proxy.revocable(box, {
    // @requires isArray(t.items) && t.items.length >= 0
    // @decreases t.items.length
    // @ensures result
    deleteProperty(t, k): boolean {
      if (t.items.length === 0) return true;
      t.items.pop();
      return Reflect.deleteProperty(h.proxy, k);
    }
  });
  return Reflect.deleteProperty(h.proxy, "x");
}

// @collections
// @requires isArray(box.items) && box.items.length >= 0
// @ensures result
export function check_setPrototypeOf(box: {items: unknown[]}): unknown {
  const h = Proxy.revocable(box, {
    // @requires isArray(t.items) && t.items.length >= 0
    // @decreases t.items.length
    // @ensures result
    setPrototypeOf(t, proto): boolean {
      if (t.items.length === 0) return true;
      t.items.pop();
      return Reflect.setPrototypeOf(h.proxy, proto);
    }
  });
  return Reflect.setPrototypeOf(h.proxy, null);
}

// @collections
// @requires isArray(box.items) && box.items.length >= 0
// @ensures result === null
export function check_getPrototypeOf(box: {items: unknown[]}): unknown {
  const h = Proxy.revocable(box, {
    // @requires isArray(t.items) && t.items.length >= 0
    // @decreases t.items.length
    // @ensures result === null
    getPrototypeOf(t): object | null {
      if (t.items.length === 0) return null;
      t.items.pop();
      return Reflect.getPrototypeOf(h.proxy);
    }
  });
  return Reflect.getPrototypeOf(h.proxy);
}

// @collections
// @requires isArray(box.items) && box.items.length >= 0
// @ensures result
export function check_isExtensible(box: {items: unknown[]}): unknown {
  const h = Proxy.revocable(box, {
    // @requires isArray(t.items) && t.items.length >= 0
    // @decreases t.items.length
    // @ensures result
    isExtensible(t): boolean {
      if (t.items.length === 0) return true;
      t.items.pop();
      return Reflect.isExtensible(h.proxy);
    }
  });
  return Reflect.isExtensible(h.proxy);
}

// @collections
// @requires isArray(box.items) && box.items.length >= 0
// @ensures !result
export function check_preventExtensions(box: {items: unknown[]}): unknown {
  const h = Proxy.revocable(box, {
    // @requires isArray(t.items) && t.items.length >= 0
    // @decreases t.items.length
    // @ensures !result
    preventExtensions(t): boolean {
      if (t.items.length === 0) return false;
      t.items.pop();
      return Reflect.preventExtensions(h.proxy);
    }
  });
  return Reflect.preventExtensions(h.proxy);
}

// @collections
// @requires isArray(box.items) && box.items.length >= 0
// @ensures result === undefined
export function check_getOwnPropertyDescriptor(box: {items: unknown[]}): unknown {
  const h = Proxy.revocable(box, {
    // @requires isArray(t.items) && t.items.length >= 0
    // @decreases t.items.length
    // @ensures result === undefined
    getOwnPropertyDescriptor(t, k): PropertyDescriptor | undefined {
      if (t.items.length === 0) return undefined;
      t.items.pop();
      return Reflect.getOwnPropertyDescriptor(h.proxy, k);
    }
  });
  return Reflect.getOwnPropertyDescriptor(h.proxy, "x");
}

// @collections
// @requires isArray(box.items) && box.items.length >= 0
// @ensures result
export function check_defineProperty(box: {items: unknown[]}): unknown {
  const h = Proxy.revocable(box, {
    // @requires isArray(t.items) && t.items.length >= 0
    // @decreases t.items.length
    // @ensures result
    defineProperty(t, k, desc): boolean {
      if (t.items.length === 0) return true;
      t.items.pop();
      return Reflect.defineProperty(h.proxy, k, {value:1, writable:true, configurable:true, enumerable:true});
    }
  });
  return Reflect.defineProperty(h.proxy, "x", {value:1, writable:true, configurable:true, enumerable:true});
}

// @collections
// @requires isArray(box.items) && box.items.length >= 0
// @ensures isArray(result) && result.length === 0
export function check_ownKeys(box: {items: unknown[]}): unknown {
  const h = Proxy.revocable(box, {
    // @requires isArray(t.items) && t.items.length >= 0
    // @decreases t.items.length
    // @ensures isArray(result) && result.length === 0
    ownKeys(t): (string | symbol)[] {
      if (t.items.length === 0) return [];
      t.items.pop();
      return Reflect.ownKeys(h.proxy);
    }
  });
  return Reflect.ownKeys(h.proxy);
}

// @collections
// @ensures result
export function check_apply(): unknown {
  const h = Proxy.revocable(function () {}, {
    // @requires forall(i, 0, args.length, i in args)
    // @decreases args.length
    // @ensures result
    apply(t, receiver, args): unknown {
      if (args.length === 0) return true;
      args.pop();
      return Reflect.apply(h.proxy, receiver, args);
    }
  });
  return Reflect.apply(h.proxy, undefined, [1, 2, 3]);
}

// @collections
// @ensures isRecord(result)
export function check_construct(): unknown {
  const h = Proxy.revocable(function () {}, {
    // @requires forall(i, 0, args.length, i in args)
    // @decreases args.length
    // @ensures isRecord(result)
    construct(t, args, newTarget): object {
      if (args.length === 0) return {};
      args.pop();
      return Reflect.construct(h.proxy, args);
    }
  });
  return Reflect.construct(h.proxy, [1, 2, 3]);
}
