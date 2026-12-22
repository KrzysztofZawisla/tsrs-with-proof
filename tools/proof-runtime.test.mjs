import assert from "node:assert/strict";
import { test } from "node:test";
import { heapSession, replaySession, schedules } from "./proof-runtime.mjs";

test("identity, cycles, descriptors, key order and detached objects", async () => {
    const session = heapSession();
    const a = {}, b = {};
    const key = Symbol("x"), other = Symbol("x");
    a.self = a;
    a[key] = b;
    a[other] = a;
    Object.defineProperty(b, "x", { value: -0, writable: true });
    Object.defineProperty(b, "lazy", { get() { throw Error("unwanted getter"); } });
    const map = new Map([[b, a], [a, b]]);
    const set = new Set([a, b]);
    const list = [, undefined, NaN, 1n, Infinity, b];
    const snap = session.snapshot([a, b, a, map, set, list]);
    assert.deepEqual(snap.roots[0], snap.roots[2]);
    assert.notDeepEqual(snap.roots[0], snap.roots[1]);
    assert.deepEqual(snap.nodes[0].fields[0].value, snap.roots[0]);
    assert.notEqual(snap.nodes[0].fields[1].key.symbol, snap.nodes[0].fields[2].key.symbol);
    assert.deepEqual(snap.nodes[2].entries[0], [snap.roots[1], snap.roots[0]]);
    assert.equal(snap.nodes[4].fields[0].key, "1");
    assert.doesNotThrow(() => JSON.stringify(snap));
    assert.throws(() => heapSession().restore(snap), /session/);
    const [aa, bb, alias, mm, ss, ll] = session.restore(snap);
    assert.notEqual(aa, a);
    assert.equal(aa, alias);
    assert.equal(aa.self, aa);
    assert.equal(aa[key], bb);
    assert.equal(aa[other], aa);
    assert.equal(mm.get(bb), aa);
    assert.ok(ss.has(bb));
    assert.ok(Object.is(bb.x, -0));
    assert.equal(0 in ll, false);
    assert.equal(1 in ll, true);
    assert.equal(ll[5], bb);
    assert.equal(Object.getOwnPropertyDescriptor(bb, "lazy").get, Object.getOwnPropertyDescriptor(b, "lazy").get);
    const diff = await session.observe([a], () => {
        delete a[key];
        b.x = 0;
        return a;
    }, { modifies: [[a, key]], preserves: [[b, "x"]] });
    assert.equal(diff.result, a);
    assert.equal(diff.changes.length, 2);
    assert.deepEqual(diff.violations, [{ object: snap.roots[1].ref, kind: "field", key: "x" }]);
    const order = await session.observe([map], () => {
        map.delete(b);
        map.set(b, a);
    }, { modifies: [] });
    assert.equal(order.violations.length, 1);
});

test("native thenable adoption, rejection identity and opaque proxies", async () => {
    const session = heapSession();
    let reads = 0;
    const token = {};
    const proxy = new Proxy({}, { ownKeys() { throw Error("observed a trap"); } });
    const thenable = { get then() {
        reads++;
        return function(resolve, reject) {
            assert.equal(this, thenable);
            resolve({ then(done) { queueMicrotask(() => done(token)); } });
            reject(0);
            throw Error("late");
        };
    } };
    const obs = await session.observe([proxy, thenable, token], () => thenable);
    assert.equal(obs.result, token);
    assert.equal(obs.outcome, "fulfilled");
    assert.equal(reads, 1);
    assert.ok(obs.opaque.includes(obs.before.roots[0].ref));
    const fail = await session.observe([], () => ({ get then() { throw token; } }));
    assert.equal(fail.outcome, "rejected");
    assert.equal(fail.result, token);
});

test("iterative traversal handles deep cyclic graphs", () => {
    const root = Object.create(null);
    let at = root;
    for (let n = 0; n < 12000; ++n) at = at.next = Object.create(null);
    at.next = root;
    const session = heapSession();
    const graph = session.snapshot([root]);
    assert.equal(graph.nodes.length, 12001);
    const [copy] = session.restore(graph);
    let last = copy;
    for (let n = 0; n < 12000; ++n) last = last.next;
    assert.equal(last.next, copy);
});

test("all FIFO interleavings with dynamically posted tasks", async () => {
    const traces = [];
    for await (const run of schedules(post => {
        let trace = "";
        post("a", () => { trace += "x"; post("a", () => { trace += "y"; }); });
        post("b", () => { trace += "z"; });
        return { finish: () => trace };
    })) traces.push(run.result);
    assert.deepEqual(traces.sort(), ["xyz", "xzy", "zxy"]);
});

test("typed views share one restored buffer", () => {
    const session = heapSession();
    const bytes = new Uint8Array([9, 8, 7, 6]);
    const view = new DataView(bytes.buffer, 1, 2);
    const snapshot = session.snapshot([bytes, view, bytes.buffer]);
    bytes[1] = 0;
    const [copy, window, buffer] = session.restore(snapshot);
    assert.equal(copy.buffer, buffer);
    assert.equal(window.buffer, buffer);
    assert.equal(window.getUint8(0), 8);
    window.setUint8(0, 42);
    assert.equal(copy[1], 42);
    assert.equal(bytes[1], 0);
});

test("tracked proxy chains restore handler aliases without calling traps", async () => {
    const session = heapSession();
    let traps = 0;
    const target = {};
    const handler = {
        ownKeys() { throw Error("ownKeys"); },
        getPrototypeOf() { throw Error("getPrototypeOf"); },
        get(t, key, receiver) {
            traps++;
            return key === "receiver" ? receiver : Reflect.get(t, key, receiver);
        },
    };
    const inner = session.proxy(target, handler);
    const pair = session.revocable(inner, handler);
    handler.outer = pair.proxy;
    target.inner = inner;
    const roots = [pair.revoke, pair.proxy, handler, target, inner, pair];
    const before = session.snapshot(roots);
    const result = await session.observe(roots, () => pair.revoke(), { modifies: [] });
    assert.deepEqual(result.violations.map(v => v.kind), ["proxy revocation"]);
    assert.deepEqual(result.opaque, []);
    const [revoke, outer, h, t, p, restored] = session.restore(before);
    assert.equal(traps, 0);
    assert.equal(h.outer, outer);
    assert.equal(restored.revoke, revoke);
    assert.equal(restored.proxy, outer);
    assert.equal(outer.receiver, outer);
    assert.equal(outer.inner, p);
    t.tag = 12;
    assert.equal(outer.tag, 12);
    assert.equal(target.tag, undefined);
    assert.throws(() => pair.proxy.tag, TypeError);
    revoke();
    restored.revoke();
    assert.throws(() => outer.tag, TypeError);
    assert.equal(p.tag, 12);
    const [again, revoked] = session.restore(result.after);
    again();
    assert.throws(() => revoked.tag, TypeError);
});

test("private brands, inherited slots, nonextensibility and cycles", async () => {
    const session = heapSession();
    class Base {
        #value;
        static {
            session.registerPrivate(this, {
                allocate: () => new Base(),
                read: obj => [obj.#value],
                write: (obj, [v]) => { obj.#value = v; },
            });
        }
        get parent() { return this.#value; }
        set parent(value) { this.#value = value; }
    }
    class Cell extends Base {
        #value;
        unused = 0;
        static {
            session.registerPrivate(this, {
                allocate: () => new Cell(),
                read: obj => [obj.#value],
                write: (obj, [v]) => { obj.#value = v; },
            });
        }
        get current() { return this.#value; }
        set current(value) { this.#value = value; }
    }
    const root = new Cell();
    const child = new Cell();
    root.current = child;
    root.parent = root;
    child.parent = root;
    child.current = child;
    delete root.unused;
    Object.freeze(root);
    const diff = await session.observe([root, child], () => { root.current = null; }, { preserves: [[root]] });
    assert.deepEqual(diff.violations.map(v => v.kind), ["private fields"]);
    const [copy, other] = session.restore(diff.before);
    assert.equal(copy instanceof Cell, true);
    assert.equal(copy instanceof Base, true);
    assert.equal(Object.isFrozen(copy), true);
    assert.equal("unused" in copy, false);
    assert.equal(copy.current, other);
    assert.equal(copy.parent, copy);
    assert.equal(other.parent, copy);
    assert.equal(other.current, other);
    copy.current = copy;
    assert.equal(root.current, null);
    assert.equal(session.restore(session.snapshot([copy]))[0].current instanceof Cell, true);
});

test("recursive activation frames, accessor closures and callable revocation", async () => {
    const session = heapSession();
    function activation(parent) {
        const env = { n: 0, parent };
        const make = frame => function add(step) { frame.n += step; return frame.n; };
        env.add = session.trackClosure(make(env), env, make);
        env.read = session.closure(env, frame => () => frame.n);
        env.back = session.closure(env, frame => () => frame.parent);
        return env;
    }
    const base = activation(null);
    const child = activation(base);
    base.parent = child;
    const view = Object.defineProperty({}, "n", { get: child.read });
    const pair = session.revocable(child.add, {});
    const obs = await session.observe([pair, child.add, child.read, child, view], () => pair.proxy(5),
        { preserves: [[child, "n"]] });
    assert.equal(obs.result, 5);
    assert.deepEqual(obs.violations.map(v => v.key), ["n"]);
    const [again, add, read, frame, alias] = session.restore(obs.before);
    assert.notEqual(add, child.add);
    assert.equal(frame.add, add);
    assert.equal(add.prototype.constructor, add);
    assert.equal(frame.read, read);
    assert.equal(frame.back().back(), frame);
    assert.equal(read(), 0);
    assert.equal(again.proxy(9), 9);
    assert.equal(alias.n, 9);
    assert.equal(frame.back().read(), 0);
    assert.equal(child.read(), 5);
    again.revoke();
    assert.throws(() => again.proxy(1), TypeError);
    assert.equal(pair.proxy(1), 6);
    const [revoked] = session.restore(session.snapshot([again.proxy]));
    assert.equal(typeof revoked, "function");
    assert.throws(() => revoked(), TypeError);
});

test("private brand survives a detached prototype and a cycle through a trap closure", () => {
    const session = heapSession();
    class Box {
        #value;
        static {
            session.registerPrivate(this, {
                allocate: () => new Box(),
                has: x => #value in x,
                read: x => [x.#value],
                write: (x, [value]) => { x.#value = value; },
            });
        }
        static read(x) { return x.#value; }
        static store(x, v) { x.#value = v; }
    }
    const target = Object.setPrototypeOf(new Box(), null);
    const imitation = Object.create(Box.prototype);
    const env = { calls: 0 };
    const handler = {
        get: session.closure(env, frame => obj => {
            frame.calls++;
            return Box.read(obj);
        }),
    };
    env.p = session.proxy(target, handler);
    Box.store(target, env.p);
    const [frame, box, fake] = session.restore(session.snapshot([env, target, imitation]));
    assert.equal(Object.getPrototypeOf(box), null);
    assert.throws(() => Box.read(fake), TypeError);
    assert.equal(Box.read(box), frame.p);
    assert.equal(frame.p.any, frame.p);
    assert.equal(frame.calls, 1);
    assert.equal(env.calls, 0);
});

test("replay reconstructs native hidden state and preserves aliases without adapters", () => {
    const s = replaySession(() => {
        let calls = 0;
        class Box {
            #link;
            link(x) { this.#link = x; return this; }
            read() { return this.#link; }
        }
        const box = new Box();
        const pair = Proxy.revocable(box, { get(t, key) { calls++; return t[key]; } });
        return { box, pair, count: () => calls };
    });
    const box = s.get(s.root, "box");
    const pair = s.get(s.root, "pair");
    const p = s.get(pair, "proxy");
    const alias = s.call(s.get(p, "link"), box, p);
    const before = s.snapshot();
    s.call(s.get(pair, "revoke"), pair);
    const failure = s.get(p, "read");
    assert.equal(failure.threw, true);
    const after = s.snapshot();
    const a = s.restore(before), b = s.restore(after);
    assert.equal(a[0].box, a[alias.index]);
    assert.notEqual(a[0].box, b[0].box);
    assert.equal(a[0].box.read(), a[p.index]);
    assert.equal(a[0].count(), 1);
    assert.equal(a[p.index].read, a[0].box.read);
    assert.equal(a[0].count(), 2);
    assert.equal(b[0].count(), 1);
    assert(b[failure.index] instanceof TypeError);
    assert.throws(() => b[p.index].read, TypeError);
    assert.throws(() => s.set(box, "x", {}), TypeError);
    assert.throws(() => s.restore({}), TypeError);
});

test("replay detects diverging identities and primitive completions", () => {
    let count = 0;
    const s = replaySession(() => ({ n: count++ }));
    s.get(s.root, "n");
    assert.throws(() => s.restore(s.snapshot()), /primitive/);
    let same = true;
    const t = replaySession(() => {
        const a = {};
        return { a, b: same ? a : {} };
    });
    t.get(t.root, "a");
    t.get(t.root, "b");
    same = false;
    assert.throws(() => t.restore(t.snapshot()), /identity/);
});
