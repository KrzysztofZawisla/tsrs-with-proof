interface Journal { items: unknown[]; done: boolean; cleaned: boolean }

// @collections
// @requires isArray(box.items) && box.items.length >= 0
// @ensures result && isArray(box.items) && box.items.length === 0
export function revokeAtEnd(box: Journal): boolean {
  const h = Proxy.revocable(box, {
    // @requires isArray(t.items) && t.items.length >= 0
    // @decreases t.items.length
    // @ensures false
    // @signals exception instanceof TypeError && isRevoked(h.proxy) && isArray(t.items) && t.items.length === 0
    has(t, k): boolean {
      if (t.items.length === 0) h.revoke();
      else t.items.pop();
      return Reflect.has(h.proxy, k);
    }
  });
  try {
    return Reflect.has(h.proxy, "done");
  } catch (e) {
    // @assert isRevoked(h.proxy)
    return e instanceof TypeError;
  }
}

// @collections
// @ensures result && box.cleaned === true && box.done === true
export function rethrowIdentity(box: Journal): boolean {
  const { proxy, revoke } = Proxy.revocable(box, {
    get(t, k, receiver) {
      try {
        return Reflect.set(receiver, k, true);
      } catch (inner) {
        revoke();
        throw inner;
      } finally {
        t.cleaned = true;
      }
    },
    set(t, k, v): boolean {
      t.done = true;
      throw t;
    }
  });
  box.done = false;
  box.cleaned = false;
  try {
    return proxy.done;
  } catch (outer) {
    // @assert isRevoked(proxy)
    return outer === box;
  }
}

// @collections
// @ensures sameValue(result, x)
export function override(x: unknown): unknown {
  const p = new Proxy({}, { has(): boolean { throw 1; } });
  try {
    return Reflect.has(p, 'x');
  } finally {
    return x;
  }
}

// @collections
// @ensures false
// @signals sameValue(exception, x)
export function throwValue(x: unknown): never {
  const p = new Proxy(function(value: unknown) { return value; }, {
    apply(t, receiver, args) {
      try { return 0; } finally { throw args[0]; }
    }
  });
  throw p(x);
}

// @collections
// @ensures sameValue(result, x)
export function catchCall(x: unknown): unknown {
  try {
    return throwValue(x);
  } catch (e) {
    return e;
  }
}

// @collections
// @ensures result
export function invalidKeys(): boolean {
  const p = new Proxy({}, { ownKeys() { return ["x", "x"]; } });
  try {
    Reflect.ownKeys(p);
    return false;
  } catch (e) {
    return e instanceof TypeError;
  }
}

// @collections
// @ensures sameValue(result, token)
export function captured(token: unknown): unknown {
  const p = new Proxy({}, {
    getPrototypeOf(): null {
      throw token;
    }
  });
  try {
    return Reflect.getPrototypeOf(p);
  } catch (e) {
    return e;
  }
}

// @collections
// @requires a.length > 0
// @ensures a.length === 0
export function cleanup(a: unknown[]): void {
  // @invariant cursor === 0 && a.length === initialLength
  for (const x of a) {
    try {
      throw x;
    } finally {
      a.length = 0;
      break;
    }
  }
}

// @collections
// @ensures sameValue(result, token)
export function measuredThroughHelper(token: unknown): unknown {
  const h = Proxy.revocable({}, {
    // @decreases 0
    // @ensures false
    // @signals sameValue(exception, token)
    get(t, k, r) {
      return throwValue(token);
    }
  });
  try {
    return Reflect.get(h.proxy, "x");
  } catch (e) {
    return e;
  }
}

// @collections
// @ensures result
export function descriptorInvariant(): boolean {
  const p = new Proxy({}, {
    defineProperty(t, k, desc) { desc.configurable = true; return true; }
  });
  try {
    Reflect.defineProperty(p, "x", { value: 1, configurable: false, enumerable: true, writable: true });
    return false;
  } catch (e) {
    return e instanceof TypeError;
  }
}
