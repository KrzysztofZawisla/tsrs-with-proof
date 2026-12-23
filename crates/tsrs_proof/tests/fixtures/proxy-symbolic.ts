interface Box { value?: number; touched: boolean }

// @collections
// @ensures target.touched === true && sameValue(result, x)
// @ensures target.value === undefined
export function traps(target: Box, x: number): number | undefined {
  const p = new Proxy(target, {
    set(t, k, v, receiver) {
      t.touched = true;
      return Reflect.set(t, k, v, receiver);
    },
    get(t, k, receiver) { return Reflect.get(t, k, receiver); },
    has(t, k) { return Reflect.has(t, k); },
    deleteProperty(t, k) { return Reflect.deleteProperty(t, k); }
  });
  const alias = p;
  alias.value = x;
  const present = "value" in p;
  // @assert present && p !== target && p === alias
  const resultValue = p.value;
  delete alias.value;
  return resultValue;
}

// @collections
// @ensures result
export function meta(target: Box): boolean {
  const p = new Proxy(target, {
    getPrototypeOf() { return null; },
    setPrototypeOf(t, proto) { return proto === null; },
    isExtensible() { return true; },
    preventExtensions() { return false; }
  });
  const proto = Reflect.getPrototypeOf(p);
  const setOk = Reflect.setPrototypeOf(p, null);
  const open = Reflect.isExtensible(p);
  const closed = Reflect.preventExtensions(p);
  return proto === null && setOk && open && !closed;
}

// @collections
// @ensures result && sameValue(target.value, x)
export function descriptors(target: Box, x: number): boolean {
  const p = new Proxy(target, {
    ownKeys() { return ["value", "touched"]; },
    defineProperty(t, k, desc) { t.value = desc.value; return true; },
    getOwnPropertyDescriptor(t, k) {
      return {value: t.value, configurable: true, enumerable: true, writable: true};
    }
  });
  const ok = Reflect.defineProperty(p, "value", {value:x, configurable:true, enumerable:true, writable:true});
  const names = Reflect.ownKeys(p);
  const desc = Reflect.getOwnPropertyDescriptor(p, "value");
  return ok && names.length === 2 && names[0] === "value" && Object.is(desc!.value, x);
}

// @collections
// @ensures sameValue(result, x)
export function callable(x: number): number {
  const p = new Proxy(function (n: number) { return n; }, {
    apply(t, receiver, args) { return args[0]; },
    construct(t, args, newTarget) { return { value: args[0] }; }
  });
  const y = p(x);
  const obj = Reflect.construct(p, [y]);
  return obj.value;
}

// @collections
// @requires isDataKey(name)
// @ensures sameValue(result, value) && sameValue(target[name], value)
export function dynamicTrap(target: { [key: string]: unknown }, name: string, value: unknown): unknown {
  const p = new Proxy(target, {
    get(t, k) { return t[k as string]; },
    set(t, k, v) { t[k as string] = v; return true; }
  });
  p[name] = value;
  return p[name];
}

// @collections
// @ensures result && target.touched === true
export function nested(target: Box): boolean {
  const p = new Proxy(target, {
    get(t, k, receiver) { return Reflect.has(receiver, k); },
    has(t, k) { t.touched = true; return Reflect.has(t, k); }
  });
  return p.touched;
}
