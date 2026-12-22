// Explicit finite-state model for deterministic job descriptions. Each edge
// runs one synchronous callback. Never use host time or ambient mutable state
// in a model. Workers expose one interleavable action per callback.
export function scheduleGraph({ initial = {}, jobs, tasks = [], workers = [], microtasks = [], shared = [], limit = 10000 }) {
    if (!Number.isSafeInteger(limit) || limit < 1) throw new RangeError("Invalid state budget");
    const states = [], edges = [], ids = new Map(), values = new Map();
    // Each named worker owns a FIFO task queue and a separate checkpoint.
    // Microtasks preempt only tasks on the same agent.
    const worker = new Set(workers);
    const checkpoints = new Map();
    const prefix = "@microtask/";
    for (const name of worker) {
        if (typeof name !== "string" || name.startsWith(prefix)) throw new TypeError("Invalid worker name");
        checkpoints.set(prefix + name, name);
    }
    function ready(s) {
        const choices = s.microtasks.length ? [null] : [];
        for (const name of Object.keys(s.queues)) {
            if (worker.has(name) ? !s.queues[prefix + name] : checkpoints.has(name) || !s.microtasks.length) {
                choices.push(name);
            }
        }
        return choices;
    }
    const negativeZero = Symbol("negative zero");
    function atom(x) {
        if (typeof x === "function" || (typeof x === "object" && x !== null)) throw new TypeError("Expected scalar cell");
        if (Object.is(x, -0)) x = negativeZero;
        if (!values.has(x)) values.set(x, values.size);
        return values.get(x);
    }
    function enqueue(s, source, job, micro = false) {
        if (typeof job !== "string" || !Object.hasOwn(jobs, job) || typeof jobs[job] !== "function") throw new TypeError("Unknown job");
        if (micro && source === null) s.microtasks.push(job);
        else {
            if (typeof source !== "string" || (!micro && source.startsWith(prefix))) throw new TypeError("Expected a task source name");
            (s.queues[source] ??= []).push(job);
        }
    }
    function intern(s) {
        if (Object.getPrototypeOf(s.vars) !== Object.prototype) throw new TypeError("Expected plain state");
        const fields = Reflect.ownKeys(s.vars).map(k => {
            const d = Object.getOwnPropertyDescriptor(s.vars, k);
            if (!d.enumerable || !d.writable || !d.configurable) throw new TypeError("Expected ordinary mutable cells");
            return [atom(k), atom(d.value)];
        });
        const key = JSON.stringify([fields, s.shared, s.microtasks, Object.entries(s.queues), s.aborted, atom(s.reason)]);
        if (ids.has(key)) return ids.get(key);
        if (states.length >= limit) return null;
        const id = states.length;
        ids.set(key, id);
        for (const q of Object.values(s.queues)) Object.freeze(q);
        for (const x of [s.vars, s.shared, s.microtasks, s.queues]) Object.freeze(x);
        states.push(Object.freeze(s));
        edges.push([]);
        return id;
    }
    const root = { vars: { ...initial }, shared: Array.from(Int32Array.from(shared)), queues: Object.create(null),
        microtasks: [], aborted: false, reason: undefined };
    for (const [source, job] of tasks) enqueue(root, source, job);
    for (const job of microtasks) enqueue(root, null, job, true);
    intern(root);
    for (let i = 0; i < states.length; i++) {
        const s = states[i];
        for (const source of ready(s)) {
            const agent = worker.has(source) ? source : checkpoints.get(source) ?? null;
            const queues = Object.create(null);
            for (const k of Object.keys(s.queues)) queues[k] = s.queues[k].slice();
            const t = { ...s, queues, vars: { ...s.vars }, microtasks: s.microtasks.slice() };
            const queue = source === null ? t.microtasks : queues[source];
            const job = queue.shift();
            if (source !== null && !queue.length) delete queues[source];
            const memory = new Int32Array(new SharedArrayBuffer(4 * s.shared.length));
            memory.set(s.shared);
            const controller = new AbortController();
            if (s.aborted) controller.abort(s.reason);
            const result = jobs[job](t.vars, {
                memory, agent, signal: controller.signal,
                abort(reason) {
                    if (reason === undefined) throw new TypeError("Use an explicit scalar abort reason");
                    controller.abort(reason);
                },
                post: (name, id) => enqueue(t, name, id),
                microtask: id => enqueue(t, agent === null ? null : prefix + agent, id, true),
            });
            if (result !== undefined) throw new TypeError("Jobs must complete synchronously without a result");
            t.aborted = controller.signal.aborted;
            t.reason = controller.signal.reason;
            t.shared = Array.from(memory);
            const to = intern(t);
            if (to === null) return { complete: false, states, edges };
            edges[i].push({ source, job, to });
        }
    }
    return { complete: true, states, edges };
}

// Universal safety and liveness over all maximal traces, without fairness.
// An eventuality fails on a terminal state or a reachable cycle avoiding it.
export function checkSchedule(graph, { always, never, eventually, until, response, done, noStarvation = false } = {}) {
    const { states, edges, complete } = graph;
    if (!complete) return { holds: null, reason: "state budget" };
    const parents = new Map([[0, null]]);
    for (const [from, list] of edges.entries()) for (const e of list) {
        if (!parents.has(e.to)) parents.set(e.to, { from, ...e });
    }
    function path(i) {
        const trace = [];
        while (i !== 0) {
            const edge = parents.get(i);
            trace.push(edge);
            i = edge.from;
        }
        return trace.reverse();
    }
    function test(f, s) {
        const value = f(s);
        if (typeof value !== "boolean") throw new TypeError("Temporal predicates must return a Boolean");
        return value;
    }
    const fail = (reason, i) => ({ holds: false, reason, trace: path(i) });
    for (const [i, s] of states.entries()) {
        if (always && !test(always, s)) return fail("always", i);
        if (never && test(never, s)) return fail("never", i);
        if (!edges[i].length && done && !test(done, s)) return fail("deadlock", i);
    }
    function avoids(reason, starts, active, allowed, terminal, maintain) {
        const finished = new Set(), depth = new Map();
        for (const start of starts) {
            if (finished.has(start) || !active(states[start])) continue;
            const trace = path(start), stack = [{ id: start, next: 0 }];
            while (stack.length) {
                const frame = stack.at(-1), i = frame.id;
                depth.set(i, trace.length);
                if ((!edges[i].length && terminal) || (maintain && !test(maintain, states[i]))) {
                    return { holds: false, reason, trace };
                }
                if (frame.next === edges[i].length) {
                    finished.add(i);
                    depth.delete(i);
                    stack.pop();
                    trace.pop();
                    continue;
                }
                const edge = edges[i][frame.next++];
                if (!allowed(edge) || finished.has(edge.to) || !active(states[edge.to])) continue;
                trace.push({ from: i, ...edge });
                if (depth.has(edge.to)) return { holds: false, reason, trace, cycle: depth.get(edge.to) };
                stack.push({ id: edge.to, next: 0 });
            }
        }
    }
    const any = () => true;
    if (eventually || until) {
        if (!eventually) throw new TypeError("until requires an eventual target");
        const bad = avoids("eventually", [0], s => !test(eventually, s), any, true, until);
        if (bad) return bad;
    }
    if (response) {
        const starts = states.flatMap((s, i) => test(response.when, s) ? [i] : []);
        const bad = avoids("response", starts, s => !test(response.then, s), any, true);
        if (bad) return bad;
    }
    if (noStarvation) {
        for (const source of new Set(states.flatMap(s => Object.keys(s.queues)))) {
            const bad = avoids("starvation", states.keys(), s => Object.hasOwn(s.queues, source), e => e.source !== source, false);
            if (bad) return { ...bad, source };
        }
    }
    return { holds: true };
}

// Each source has one FIFO head. The reachable pairs form a bisimulation
// when observations agree and both sides can match every source label.
export function equivalentSchedules(left, right, observeLeft, observeRight = observeLeft) {
    if (!left.complete || !right.complete) return { equivalent: null };
    const pairs = [[0, 0, []]], seen = new Set();
    for (const [a, b, trace] of pairs) {
        const key = a + "/" + b;
        if (seen.has(key)) continue;
        seen.add(key);
        const x = observeLeft(left.states[a]), y = observeRight(right.states[b]);
        if (!Array.isArray(x) || !Array.isArray(y)) throw new TypeError("Expected observation vectors");
        if (x.length !== y.length || Array.from(x).some((v, i) => !Object.is(v, y[i]))) return { equivalent: false, trace };
        const rhs = new Map(right.edges[b].map(e => [e.source, e.to]));
        for (const { source, to } of left.edges[a]) {
            if (!rhs.has(source)) return { equivalent: false, trace: [...trace, source] };
            pairs.push([to, rhs.get(source), [...trace, source]]);
            rhs.delete(source);
        }
        if (rhs.size) return { equivalent: false, trace: [...trace, rhs.keys().next().value] };
    }
    return { equivalent: true, pairs: seen.size };
}

// Sleep-set reduction for terminal observations of terminating scenarios.
// Suppress a sibling only while each intervening step forms an exact diamond.
export function* terminalSchedules(graph) {
    if (!graph.complete) throw new RangeError("Incomplete transition graph");
    const { states, edges } = graph;
    const incoming = states.map(() => 0);
    for (const list of edges) for (const e of list) incoming[e.to]++;
    const ready = incoming.flatMap((n, i) => n ? [] : [i]);
    for (const i of ready) for (const e of edges[i]) if (!--incoming[e.to]) ready.push(e.to);
    if (ready.length !== states.length) throw new RangeError("Use checkSchedule for cycles");
    function after(a, b) {
        return edges[a.to].find(e => e.source === b.source && e.job === b.job);
    }
    const todo = [{ id: 0, order: [], sleep: [] }];
    while (todo.length) {
        const { id, order, sleep } = todo.pop();
        if (!edges[id].length) yield { order, state: states[id] };
        for (const a of edges[id]) {
            if (sleep.includes(a)) continue;
            const keep = [];
            for (const b of sleep) {
                const ab = after(a, b), ba = after(b, a);
                if (ab && ba && ab.to === ba.to) keep.push(ab);
            }
            todo.push({ id: a.to, order: [...order, a.source], sleep: keep });
            sleep.push(a);
        }
    }
}
