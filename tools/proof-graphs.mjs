// Rooted concrete comparisons for ordinary data heaps. Unknown external
// behavior stays opaque. No getter, proxy trap or user iterator is invoked.
import { types } from "node:util";

function kind(value) {
    if (types.isProxy(value) || typeof value === "function") return null;
    const proto = Reflect.getPrototypeOf(value);
    if (Array.isArray(value)) return proto === Array.prototype ? "array" : null;
    if (types.isMap(value)) return proto === Map.prototype ? "map" : null;
    if (types.isSet(value)) return proto === Set.prototype ? "set" : null;
    if (proto === null) return "dictionary";
    return proto === Object.prototype ? "record" : null;
}
function reference(x) {
    return x !== null && (typeof x === "object" || typeof x === "function");
}
function slots(x, tag) {
    const out = [];
    if (tag === "map") for (const [k,v] of Map.prototype.entries.call(x)) out.push(k,v);
    if (tag === "set") for (const v of Set.prototype.values.call(x)) out.push(v);
    for (const k of Reflect.ownKeys(x)) {
        const d = Object.getOwnPropertyDescriptor(x,k);
        if (!Object.hasOwn(d, "value")) return null;
        out.push(k, d.enumerable, d.writable, d.configurable, d.value);
    }
    return out;
}

// Root positions, key order and collection iteration order force the
// correspondence. One bidirectional mapping covers every root and cycle.
export function equivalentHeaps(left, right, { anchors = [] } = {}) {
    if (left.length !== right.length) return false;
    const forward = new Map(), reverse = new Map(), seen = new Set();
    for (const [a,b] of anchors) {
        if (!reference(a) || !reference(b) || (forward.has(a) && forward.get(a) !== b) ||
            (reverse.has(b) && reverse.get(b) !== a)) throw new TypeError("Invalid input correspondence");
        forward.set(a,b);
        reverse.set(b,a);
    }
    const work = Array.from(left, (x,i) => [x,right[i]]);
    while (work.length) {
        const [a,b] = work.pop();
        if (!reference(a) || !reference(b)) {
            if (!Object.is(a,b)) return false;
            continue;
        }
        if ((forward.has(a) && forward.get(a) !== b) || (reverse.has(b) && reverse.get(b) !== a)) return false;
        if (seen.has(a)) continue;
        seen.add(a);
        forward.set(a,b);
        reverse.set(b,a);
        const t = kind(a), u = kind(b);
        if (!t || !u) return null;
        if (t !== u || Object.isExtensible(a) !== Object.isExtensible(b)) return false;
        const x = slots(a,t), y = slots(b,u);
        if (!x || !y) return null;
        if (x.length !== y.length || Reflect.ownKeys(a).length !== Reflect.ownKeys(b).length) return false;
        for (let i=0; i<x.length; i++) work.push([x[i],y[i]]);
    }
    return true;
}

// The separating conjunction of concrete ownership regions, including
// aliases through Map keys. Intrinsic prototypes are outside the regions.
export function disjointHeaps(...regions) {
    const owners = new Map();
    for (const [index, roots] of regions.entries()) {
        const todo = Array.from(roots);
        while (todo.length) {
            const x = todo.pop();
            if (!reference(x)) continue;
            if (owners.has(x)) {
                if (owners.get(x) !== index) return false;
                continue;
            }
            owners.set(x,index);
            const tag = kind(x);
            const children = tag && slots(x,tag);
            if (!children) return null;
            for (const child of children) todo.push(child);
        }
    }
    return true;
}
