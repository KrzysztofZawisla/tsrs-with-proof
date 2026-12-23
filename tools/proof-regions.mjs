// A regular heap describes a possibly infinite forest of fresh nodes with
// cross-edges to a finite set of named objects. Each fresh edge allocates
// once per parent instance and field. A recursive rule is not an alias.
function edge(term, model) {
    if (typeof term === "function") throw new TypeError("Expected data");
    if (term === null || typeof term !== "object") return null;
    const keys = Reflect.ownKeys(term);
    const kind = keys[0];
    if (keys.length !== 1 || (kind !== "fresh" && kind !== "ref") ||
        typeof term[kind] !== "string" || !Object.hasOwn(model.nodes, term[kind])) {
        throw new TypeError("Invalid heap edge");
    }
    return kind;
}

function record(model, name) {
    const obj = model.nodes[name];
    if (!obj || ![Object.prototype, null].includes(Object.getPrototypeOf(obj)) || Array.isArray(obj)) {
        throw new TypeError("Expected a record rule");
    }
    for (const key of Reflect.ownKeys(obj)) {
        const d = Object.getOwnPropertyDescriptor(obj, key);
        if (!Object.hasOwn(d, "value") || !d.enumerable || !d.writable || !d.configurable) {
            throw new TypeError("Expected ordinary data fields");
        }
    }
    return obj;
}

// The relation on fresh rules may be many-to-many. The relation on named
// identities must be bijective across all roots, including back edges.
export function equivalentRegularHeaps(left, right) {
    if (left.roots.length !== right.roots.length) return false;
    const todo = Array.from(left.roots, (v, i) => [v, right.roots[i]]);
    const forward = new Map(), reverse = new Map(), checked = new Set();
    while (todo.length) {
        const [a, b] = todo.pop();
        const kind = edge(a, left), other = edge(b, right);
        if (!kind || !other) {
            if (!Object.is(a, b)) return false;
            continue;
        }
        // A singleton named object can implement a uniquely used fresh
        // edge. Deciding mixed encodings needs a separate uniqueness proof.
        if (kind !== other) return null;
        const x = a[kind], y = b[kind];
        if (kind === "ref") {
            if ((forward.has(x) && forward.get(x) !== y) ||
                (reverse.has(y) && reverse.get(y) !== x)) return false;
            forward.set(x, y);
            reverse.set(y, x);
        }
        const key = JSON.stringify([kind, x, y]);
        if (checked.has(key)) continue;
        checked.add(key);
        const u = record(left, x), v = record(right, y);
        if (Object.getPrototypeOf(u) !== Object.getPrototypeOf(v)) return false;
        const keys = Reflect.ownKeys(u), others = Reflect.ownKeys(v);
        if (keys.length !== others.length) return false;
        for (const [i, k] of keys.entries()) {
            if (k !== others[i]) return false;
            todo.push([u[k], v[k]]);
        }
    }
    return true;
}

// Each group owns the closed reachable region of its roots. Aliases within
// a group are legal. Omitted roots are the frame and may point into regions.
export function separateRegularHeap(model, groups = model.roots.map((_, i) => [i])) {
    const names = new Map(), roots = new Map();
    for (const [region, indexes] of groups.entries()) {
        const todo = [], visited = new Set();
        for (const index of indexes) {
            if (!Number.isSafeInteger(index) || index < 0 || index >= model.roots.length) {
                throw new RangeError("Invalid root index");
            }
            const value = model.roots[index];
            if (edge(value, model)) {
                if (roots.has(index) && roots.get(index) !== region) return false;
                roots.set(index, region);
                todo.push(value);
            }
        }
        while (todo.length) {
            const value = todo.pop(), kind = edge(value, model);
            if (!kind) continue;
            const name = value[kind];
            if (kind === "ref") {
                if (names.has(name) && names.get(name) !== region) return false;
                names.set(name, region);
            }
            if (visited.has(name)) continue;
            visited.add(name);
            const fields = record(model, name);
            for (const k of Reflect.ownKeys(fields)) todo.push(fields[k]);
        }
    }
    return true;
}
