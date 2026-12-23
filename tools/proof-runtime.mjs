// Node-only observations for concrete executions. IDs belong to one session.
// Hidden state requires cooperation at allocation time. No source evaluation
// or global replacement of builtins is involved.
import { isDeepStrictEqual, types } from "node:util";

export { checkLtl } from "./proof-ltl.mjs";
export { deriveModels, modelHeap } from "./proof-model.mjs";
export { equivalentHeaps, disjointHeaps } from "./proof-graphs.mjs";
export { equivalentRegularHeaps, separateRegularHeap } from "./proof-regions.mjs";
export { checkUnboundedQueue, checkThenable } from "./proof-fifo.mjs";
export { atomicGraph, atomicRegister, workersFinished } from "./proof-workers.mjs";
export { terminalSchedules, scheduleGraph, checkSchedule, equivalentSchedules } from "./proof-schedules.mjs";

const typedPrototype = Object.getPrototypeOf(Uint8Array.prototype);
const viewTypes = new Map([
    Int8Array, Uint8Array, Uint8ClampedArray, Int16Array, Uint16Array,
    Int32Array, Uint32Array, Float32Array, Float64Array, BigInt64Array, BigUint64Array,
    DataView, globalThis.Float16Array,
].filter(Boolean).map(ctor => [ctor.name, ctor]));

export function heapSession() {
    const ids = new Map();
    const snapshots = new WeakSet();
    const proxies = new WeakMap();
    const revokers = new WeakMap();
    const privateTypes = new Map();
    const closures = new WeakMap();
    const allocated = new WeakSet();

    function proxy(target, handler) {
        const value = new Proxy(target, handler);
        proxies.set(value, { target, handler, revocable: false, revoked: false });
        return value;
    }

    function revocable(target, handler) {
        const pair = Proxy.revocable(target, handler);
        const state = { target, handler, revocable: true, revoked: false };
        const revoke = pair.revoke;
        // Keep the native revoker's non-constructibility, arity and empty name.
        pair.revoke = () => {
            revoke();
            state.revoked = true;
            state.target = state.handler = null;
        };
        Object.defineProperty(pair.revoke, "name", { value: "" });
        proxies.set(pair.proxy, state);
        revokers.set(pair.revoke, pair.proxy);
        return pair;
    }

    // The class supplies these trusted operations from its private scope.
    // Reading must only extract fields. Allocation must install the brand
    // without depending on the data to be restored (it may be cyclic).
    function registerPrivate(ctor, { allocate, read, write, has }) {
        if (typeof ctor !== "function" || types.isProxy(ctor) ||
            (has !== undefined && (typeof has !== "function" || types.isProxy(has))) ||
            [allocate, read, write].some(f => typeof f !== "function" || types.isProxy(f))) {
            throw new TypeError("Expected a class and private slot operations");
        }
        const prototype = Reflect.getOwnPropertyDescriptor(ctor, "prototype")?.value;
        if (!prototype || typeof prototype !== "object" || types.isProxy(prototype) || privateTypes.has(prototype)) {
            throw new TypeError("Expected a fresh ordinary class prototype");
        }
        const lineage = [];
        for (let p = prototype; p && !types.isProxy(p); p = Reflect.getPrototypeOf(p)) lineage.push(p);
        privateTypes.set(prototype, { allocate, read, write, has, lineage });
    }

    // A changed [[Prototype]] need not remove a private brand. An optional
    // class-local '#field in object' predicate distinguishes such instances
    // from ordinary records with a forged prototype. Prefer the most derived
    // matching allocator when several registered brands belong to one class.
    function privateLineage(value, prototype) {
        if (!privateTypes.size || privateTypes.has(value)) return [];
        let selected;
        for (const [brand, codec] of privateTypes) {
            if (codec.has ? !codec.has(value) : prototype !== brand) continue;
            if (!selected || codec.lineage.includes(selected[0])) selected = codec.lineage;
            else if (!selected.includes(brand)) throw new TypeError("Incompatible private brands");
        }
        return selected?.filter(p => privateTypes.has(p)) ?? [];
    }

    // A frame is an ordinary object. A factory must close over the frame
    // itself and defer reading its cells until invocation. Sibling closures
    // share one frame and distinct recursive activations use distinct frames.
    function trackClosure(fn, environment, factory) {
        if (typeof fn !== "function" || typeof factory !== "function" ||
            types.isProxy(fn) || types.isProxy(factory) || closures.has(fn) || revokers.has(fn) ||
            !environment || typeof environment !== "object" || types.isProxy(environment)) {
            throw new TypeError("Expected a fresh function, ordinary environment and closure factory");
        }
        closures.set(fn, { environment, factory });
        return fn;
    }
    function closure(environment, factory) {
        return trackClosure(factory(environment), environment, factory);
    }

    function id(value) {
        if (!ids.has(value)) ids.set(value, ids.size + 1);
        return ids.get(value);
    }

    function snapshot(roots) {
        const queue = [];
        const seen = new Set();
        const nodes = [];
        function encode(value) {
            switch (typeof value) {
                case "undefined": return { kind: "undefined" };
                case "bigint": return { bigint: String(value) };
                case "number":
                    if (Object.is(value, -0)) return { number: "-0" };
                    return Number.isFinite(value) ? value : { number: String(value) };
                case "symbol": return { symbol: id(value), description: value.description };
                case "function":
                case "object":
                    if (value === null) return null;
                    if (!seen.has(value)) {
                        seen.add(value);
                        queue.push(value);
                    }
                    return { ref: id(value) };
                default: return value;
            }
        }

        const inputs = roots.map(encode);
        for (const value of queue) {
            const node = { id: id(value), kind: typeof value, fields: [] };
            nodes.push(node);
            // Even ownKeys or getPrototypeOf could run arbitrary traps.
            if (types.isProxy(value)) {
                const state = proxies.get(value);
                if (!state) node.opaque = "Proxy";
                else node.proxy = {
                    revocable: state.revocable,
                    revoked: state.revoked,
                    target: encode(state.target),
                    handler: encode(state.handler),
                };
                continue;
            }
            if (revokers.has(value)) node.revoker = encode(revokers.get(value));
            if (closures.has(value)) node.environment = encode(closures.get(value).environment);
            if (types.isWeakMap(value) || types.isWeakSet(value) || types.isPromise(value)) {
                node.opaque = "unobservable internal slots";
            }
            const prototype = Reflect.getPrototypeOf(value);
            node.prototype = encode(prototype);
            for (const p of privateLineage(value, prototype)) {
                const raw = privateTypes.get(p).read(value);
                if (types.isProxy(raw) || !Array.isArray(raw)) throw new TypeError("Expected an array of private slots");
                const values = [];
                for (let i = 0; i < raw.length; i++) {
                    const d = Reflect.getOwnPropertyDescriptor(raw, i);
                    if (!d || !("value" in d)) throw new TypeError("Private slot list must contain data values");
                    values.push(encode(d.value));
                }
                node.privateFields ??= [];
                node.privateFields.push({ brand: encode(p), values });
            }
            node.extensible = Reflect.isExtensible(value);
            if (Array.isArray(value)) node.kind = "Array";
            if (types.isMap(value)) {
                node.kind = "Map";
                node.entries = [];
                Map.prototype.forEach.call(value, (v, k) => node.entries.push([encode(k), encode(v)]));
            } else if (types.isSet(value)) {
                node.kind = "Set";
                node.entries = [];
                Set.prototype.forEach.call(value, v => node.entries.push(encode(v)));
            } else if (types.isDate(value)) {
                node.time = encode(Date.prototype.getTime.call(value));
            } else if (types.isArrayBufferView(value)) {
                const proto = types.isDataView(value) ? DataView.prototype : typedPrototype;
                try {
                    const get = name => Reflect.get(proto, name, value);
                    node.view = {
                        type: types.isDataView(value) ? "DataView" : get(Symbol.toStringTag),
                        buffer: encode(get("buffer")),
                        offset: get("byteOffset"),
                        length: get(types.isDataView(value) ? "byteLength" : "length"),
                    };
                } catch { node.opaque = "unavailable view"; }
            } else if (types.isAnyArrayBuffer(value)) {
                try { node.bytes = Array.from(new Uint8Array(value)); }
                catch { node.opaque = "unavailable buffer"; }
            }
            for (const key of Reflect.ownKeys(value)) {
                const d = Reflect.getOwnPropertyDescriptor(value, key);
                if (!d) throw new Error("Unstable own property during observation");
                const field = { key: encode(key), enumerable: d.enumerable, configurable: d.configurable };
                if ("value" in d) {
                    field.value = encode(d.value);
                    field.writable = d.writable;
                } else {
                    field.get = encode(d.get);
                    field.set = encode(d.set);
                }
                node.fields.push(field);
            }
        }
        const graph = { roots: inputs, nodes };
        snapshots.add(graph);
        return graph;
    }

    // Allocate before linking. Never write into a live application object.
    // Untracked functions, symbols and registered prototypes remain session
    // references. Tracked callable objects get fresh identities.
    function restore(graph) {
        if (!snapshots.has(graph)) throw new TypeError("Expected an in-memory snapshot from this session");
        const original = new Map(Array.from(ids, ([object, index]) => [index, object]));
        const copies = new Map();
        const shared = new Set([Object.prototype, Array.prototype, Function.prototype,
            Map.prototype, Set.prototype, Date.prototype, ArrayBuffer.prototype, typedPrototype,
            ...Array.from(viewTypes.values(), ctor => ctor.prototype)]);
        const decode = value => {
            if (value === null || typeof value !== "object") return value;
            if ("ref" in value) {
                if (!copies.has(value.ref)) throw new TypeError("Unknown reference");
                return copies.get(value.ref);
            }
            if ("symbol" in value) return original.get(value.symbol);
            if ("number" in value) return Number(value.number);
            if ("bigint" in value) return BigInt(value.bigint);
            if (value.kind === "undefined") return undefined;
            throw new TypeError("Unknown heap value");
        };
        const fresh = new Set();
        const deferred = [];
        const processed = new Set();
        function claim(value) {
            if (value === null || !["object", "function"].includes(typeof value) ||
                types.isProxy(value) || ids.has(value) || allocated.has(value)) {
                throw new TypeError("Allocator must return a fresh non-proxy object");
            }
            allocated.add(value);
            return value;
        }
        for (const n of graph.nodes) {
            if (!original.has(n.id) || processed.has(n.id)) throw new TypeError("Invalid snapshot ID");
            processed.add(n.id);
            const live = original.get(n.id);
            if (n.proxy || n.revoker || n.environment) {
                deferred.push(n);
                continue;
            }
            if (n.opaque || types.isSharedArrayBuffer(live) ||
                types.isRegExp(live) || types.isBoxedPrimitive(live) || types.isNativeError(live)) {
                throw new TypeError("Cannot restore internal slots of node " + n.id);
            }
            if (typeof live === "function" || shared.has(live) || privateTypes.has(live)) {
                copies.set(n.id, live);
                continue;
            }
            let copy;
            if (n.privateFields) {
                const prototype = original.get(n.privateFields[0].brand.ref);
                if (n.kind !== "object" || n.view || n.bytes || n.time !== undefined) {
                    throw new TypeError("Private adapters require ordinary instances");
                }
                copy = claim(privateTypes.get(prototype).allocate());
                if (typeof copy !== "object" || Reflect.getPrototypeOf(copy) !== prototype) {
                    throw new TypeError("Private allocator returned the wrong class");
                }
            } else if (n.kind === "Array") copy = [];
            else if (n.kind === "Map") copy = new Map();
            else if (n.kind === "Set") copy = new Set();
            else if (n.time !== undefined) copy = new Date(decode(n.time));
            else if (n.bytes) copy = Uint8Array.from(n.bytes).buffer;
            else copy = Object.create(null);
            copies.set(n.id, copy);
            fresh.add(n.id);
        }
        for (const n of graph.nodes) {
            if (!n.view) continue;
            const ctor = viewTypes.get(n.view.type);
            if (!ctor) throw new TypeError("Unsupported view type");
            copies.set(n.id, new ctor(decode(n.view.buffer), n.view.offset, n.view.length));
        }
        // A proxy needs its real target at allocation, including when that
        // target is itself a proxy or a restored function. Only these native
        // dependencies constrain allocation order. Handler fields, private
        // slots and lexical cells may form arbitrary cycles.
        const waiting = new Map();
        const revokeByProxy = new Map();
        for (const n of deferred) {
            const deps = n.proxy ? [n.proxy.target, n.proxy.handler] : [n.revoker ?? n.environment];
            const missing = deps.find(ref => ref && !copies.has(ref.ref));
            if (missing) {
                if (!waiting.has(missing.ref)) waiting.set(missing.ref, []);
                waiting.get(missing.ref).push(n);
                continue;
            }
            let copy;
            if (n.proxy) {
                const { target, handler, revocable: canRevoke, revoked } = n.proxy;
                if (canRevoke) {
                    // Revocation severs target and handler references. A
                    // temporary target preserves callability and constructibility.
                    const pair = revoked ? revocable(original.get(n.id), {}) : revocable(decode(target), decode(handler));
                    if (revoked) pair.revoke();
                    copy = pair.proxy;
                    revokeByProxy.set(n.id, pair.revoke);
                } else {
                    copy = proxy(decode(target), decode(handler));
                }
            } else if (n.revoker) {
                copy = revokeByProxy.get(n.revoker.ref);
                if (!copy) throw new TypeError("Missing revocable proxy");
                fresh.add(n.id);
            } else {
                const { factory } = closures.get(original.get(n.id));
                const environment = decode(n.environment);
                copy = trackClosure(claim(factory(environment)), environment, factory);
                fresh.add(n.id);
            }
            copies.set(n.id, copy);
            for (const pending of waiting.get(n.id) ?? []) deferred.push(pending);
            waiting.delete(n.id);
        }
        if (waiting.size) throw new TypeError("Invalid proxy or environment dependencies");
        for (const n of graph.nodes) {
            if (!fresh.has(n.id)) continue;
            const target = copies.get(n.id);
            Object.setPrototypeOf(target, decode(n.prototype));
            if (n.privateFields || n.environment || n.revoker) {
                // A constructor or function factory may introduce own
                // properties that had been deleted before the snapshot.
                const keys = new Set(n.fields.map(f => decode(f.key)));
                for (const key of Reflect.ownKeys(target)) {
                    if (n.privateFields && Reflect.getOwnPropertyDescriptor(target, key).configurable) {
                        // Recreate public fields in snapshot order even if
                        // they were removed and added back in another order.
                        Reflect.deleteProperty(target, key);
                    } else if (!keys.has(key) && !Reflect.deleteProperty(target, key)) {
                        throw new TypeError("Allocator returned an incompatible own property");
                    }
                }
            }
            if (n.kind === "Map") {
                for (const [k, v] of n.entries) Map.prototype.set.call(target, decode(k), decode(v));
            } else if (n.kind === "Set") {
                for (const item of n.entries) Set.prototype.add.call(target, decode(item));
            }
            for (const f of n.fields) {
                // The restored buffer already contains the original bit patterns, including NaN payloads.
                if (n.view && n.view.type !== "DataView" && typeof f.key === "string" && /^(0|[1-9]\d*)$/.test(f.key)) continue;
                const d = Object.create(null);
                d.enumerable = f.enumerable;
                d.configurable = f.configurable;
                if ("value" in f) {
                    d.value = decode(f.value);
                    d.writable = f.writable;
                } else {
                    d.get = decode(f.get);
                    d.set = decode(f.set);
                }
                Object.defineProperty(target, decode(f.key), d);
            }
            if (!n.extensible) Object.preventExtensions(target);
        }
        for (const n of graph.nodes) {
            if (!n.privateFields) continue;
            const target = copies.get(n.id);
            for (const { brand, values } of n.privateFields) {
                privateTypes.get(decode(brand)).write(target, values.map(decode));
            }
        }
        return graph.roots.map(decode);
    }

    // Snapshot detached subgraphs too, so unlinking cannot hide later writes.
    async function observe(roots, run, { modifies, preserves = [] } = {}) {
        roots = [...roots];
        const before = snapshot(roots);
        const live = new Set(before.nodes.map(n => n.id));
        const retained = Array.from(ids.keys()).filter(v => live.has(ids.get(v)));
        let outcome, result;
        try {
            result = await run();
            outcome = "fulfilled";
        } catch (e) {
            result = e;
            outcome = "rejected";
        }
        const after = snapshot([...roots, result, ...retained]);
        after.roots.length = roots.length + 1;
        const index = new Map(after.nodes.map(n => [n.id, n]));
        const changes = [];
        const violations = [];
        const keyOf = key => typeof key === "symbol" ? { symbol: id(key), description: key.description } : String(key);
        function changed(object, kind, key) {
            const matches = rule => {
                if (ids.get(rule[0]) !== object) return false;
                return rule.length === 1 || (kind === "field" && isDeepStrictEqual(keyOf(rule[1]), key));
            };
            const diff = { object, kind, key };
            changes.push(diff);
            if ((modifies && !modifies.some(matches)) || preserves.some(matches)) violations.push(diff);
        }

        for (const { id: object, fields, privateFields, proxy: previous, ...meta } of before.nodes) {
            const { id: current, fields: next, privateFields: slots, proxy: now, ...other } = index.get(object);
            if (!isDeepStrictEqual(previous, now)) changed(current, "proxy revocation");
            if (!isDeepStrictEqual(privateFields, slots)) changed(current, "private fields");
            if (!isDeepStrictEqual(meta, other)) changed(current, "metadata or internal state");
            const table = list => new Map(list.map(f => [JSON.stringify(f.key), f]));
            const a = table(fields), b = table(next);
            for (const slot of new Set([...a.keys(), ...b.keys()])) {
                if (!isDeepStrictEqual(a.get(slot), b.get(slot))) {
                    changed(object, "field", (a.get(slot) ?? b.get(slot)).key);
                }
            }
            const shared = (x, y) => Array.from(x.keys()).filter(k => y.has(k));
            if (!isDeepStrictEqual(shared(a, b), shared(b, a))) changed(object, "key order");
        }
        const opaque = after.nodes.filter(n => n.opaque).map(n => n.id);
        return { before, after, outcome, result, changes, violations, opaque };
    }
    return { snapshot, restore, observe, proxy, revocable, registerPrivate, closure, trackClosure };
}

// Replay fresh scenarios. Choose the next nonempty task source, preserving FIFO
// within each source. A job may append more work. The scenario supplies a
// checkpoint for host work when required. Never replace the host Promise.
export async function* schedules(create, { nativeCheckpoint = false } = {}) {
    const pending = [[]];
    while (pending.length) {
        const prefix = pending.pop();
        const queues = new Map();
        const order = [];
        function post(source, job, { signal } = {}) {
            if (typeof source !== "string" || typeof job !== "function") throw new TypeError("Expected source name and callback");
            if (!queues.has(source)) queues.set(source, []);
            queues.get(source).push({ job, signal });
        }
        const { finish, checkpoint } = create(post);
        if (nativeCheckpoint) await new Promise(resolve => setImmediate(resolve));
        for (;;) {
            const ready = Array.from(queues.keys()).filter(k => queues.get(k).length);
            if (!ready.length) break;
            const source = prefix[order.length] ?? ready[0];
            if (!ready.includes(source)) throw new Error("Nondeterministic scenario during replay");
            if (order.length >= prefix.length) {
                for (const alternate of ready.slice(1).reverse()) pending.push([...order, alternate]);
            }
            order.push(source);
            const { job, signal } = queues.get(source).shift();
            if (!signal?.aborted) job();
            if (nativeCheckpoint) await new Promise(resolve => setImmediate(resolve));
            if (checkpoint) await checkpoint();
        }
        if (order.length < prefix.length) throw new Error("Scenario ended before replay prefix");
        yield { order, result: await finish() };
    }
}

// Deterministic reconstruction by executing the original allocation and
// operation history. No inspection of proxies, brands or lexical cells.
export function replaySession(create) {
    const log = [];
    const snapshots = new WeakMap();
    const slots = new WeakMap();
    const observed = new WeakSet();
    const live = [];
    const reference = v => typeof v === "function" || (v !== null && typeof v === "object");
    function token(index, threw) {
        const handle = Object.freeze({ index, threw });
        slots.set(handle, index);
        return handle;
    }
    function append(values, invoke, aliases) {
        let value, threw = false;
        try { value = invoke(); }
        catch (reason) { threw = true; value = reason; }
        if (types.isPromise(value)) throw new TypeError("Replay requires synchronous operations");
        const index = values.length;
        if (aliases) {
            const expected = live[index];
            if (threw !== (log[index - 1]?.threw ?? false)) throw new Error("Replay completion changed");
            if (reference(expected)) {
                if (!reference(value) || typeof value !== typeof expected || observed.has(value) ||
                    (aliases.forward.has(expected) && aliases.forward.get(expected) !== value) ||
                    (aliases.reverse.has(value) && aliases.reverse.get(value) !== expected)) {
                    throw new Error("Replay identity changed");
                }
                aliases.forward.set(expected, value);
                aliases.reverse.set(value, expected);
            } else if (!Object.is(value, expected)) {
                throw new Error("Replay primitive changed");
            }
        } else if (reference(value)) observed.add(value);
        values.push(value);
        return threw;
    }
    if (append(live, create) || !reference(live[0])) throw new TypeError("Expected a fresh root");
    let active = false;
    function record(op, args) {
        if (active) throw new Error("Reentrant recording");
        for (const arg of args) {
            if (reference(arg) && !slots.has(arg)) throw new TypeError("Use a handle from this session");
        }
        const run = values => op(...args.map(arg => slots.has(arg) ? values[slots.get(arg)] : arg));
        active = true;
        const threw = append(live, () => run(live));
        active = false;
        log.push({ run, threw });
        return token(log.length, threw);
    }
    return Object.freeze({
        root: token(0, false),
        get: (target, key) => record(Reflect.get, [target, key]),
        set: (target, key, value) => record(Reflect.set, [target, key, value]),
        call: (fn, receiver, ...args) => record((f, self, ...xs) => Reflect.apply(f, self, xs), [fn, receiver, ...args]),
        construct: (fn, ...args) => record((f, ...xs) => Reflect.construct(f, xs), [fn, ...args]),
        snapshot() {
            if (active) throw new Error("Incomplete recording");
            const mark = Object.freeze({});
            snapshots.set(mark, log.length);
            return mark;
        },
        restore(mark) {
            if (active || !snapshots.has(mark)) throw new TypeError("Expected a checkpoint from this session");
            const values = [];
            const aliases = { forward: new Map(), reverse: new Map() };
            active = true;
            try {
                append(values, create, aliases);
                for (let i = 0; i < snapshots.get(mark); i++) {
                    append(values, () => log[i].run(values), aliases);
                }
                for (const value of values) if (reference(value)) observed.add(value);
                return values;
            } finally { active = false; }
        },
    });
}
