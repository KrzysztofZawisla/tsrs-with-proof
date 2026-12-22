// @finite
// @ensures result == 371
export function liveCallbacks(): number {
  const xs = [1, 2, 3];
  let total = 0;
  xs.forEach((v, i, a) => {
    if (i === 0) {
      a[1] = 7;
      a.push(9);
    }
    total = v * (i === 0 ? 1 : i === 1 ? 10 : 100) + total;
  });
  return total;
}

// @finite
// @ensures result == 139
export function mapOrder(): number {
  const m = new Map([[1, 1], [2, 2], [3, 3]]);
  let out = 0;
  m.forEach((v, k, alias) => {
    if (k === 1) {
      alias.delete(2);
      m.set(2, 9);
    }
    out = out * 10 + v;
  });
  return out;
}

// @finite
// @ensures result == 132
export function setOrder(): number {
  const s = new Set([1, 2, 3]);
  let out = 0;
  s.forEach(v => {
    if (v === 1) {
      s.delete(2);
      s.add(2);
    }
    out = out * 10 + v;
  });
  return out;
}

// @finite
// @ensures result == 215
export function proxyEffects(): number {
  const target = { value: 0 };
  let log = 0;
  const proxy = new Proxy(target, {
    get(t, key, receiver) {
      log = log * 10 + 1;
      return Reflect.get(t, key, receiver);
    },
    set(t, key, value, receiver) {
      log = log * 10 + 2;
      return Reflect.set(t, key, value + 1, receiver);
    }
  });
  const alias = proxy;
  if (proxy === target || proxy !== alias) return 0;
  alias.value = 4;
  const seen = proxy.value;
  return log * 10 + seen;
}
