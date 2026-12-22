import { checkSchedule } from "./proof-schedules.mjs";

// Abstract interpretation of a FIFO of arbitrary length. A nonempty tail
// denotes every nonempty word over that set of job names. Keep exact prefix
// order and split the derivative of the tail into empty/nonempty cases.
export function checkUnboundedQueue({ initial, queue, step, safe, eventually,
    prefix = 3, limit = 10000 }) {
    if (!Number.isSafeInteger(prefix) || prefix < 1 || !Number.isSafeInteger(limit) || limit < 1) {
        throw new RangeError("Invalid abstraction budget");
    }
    const states = [], seen = new Map(), pendingEdges = [];
    function enqueue(state, head, tail, abstract, parent) {
        if (typeof state !== "string" || head.some(x => typeof x !== "string")) {
            throw new TypeError("Expected string control states and job names");
        }
        if (head.length > prefix) {
            tail = [...new Set([...tail, ...head.slice(prefix)])].sort();
            head = head.slice(0, prefix);
            abstract = true;
        }
        const key = JSON.stringify([state, head, tail, abstract]);
        const id = seen.get(key) ?? states.length;
        if (parent >= 0) pendingEdges[parent].add(id);
        if (seen.has(key)) return true;
        if (states.length >= limit) return false;
        seen.set(key, id);
        pendingEdges.push(new Set());
        states.push({ state, head, tail, abstract, parent });
        return true;
    }
    enqueue(initial, Array.from(queue), [], false, -1);
    let unknown = null;
    for (let i = 0; i < states.length; i++) {
        const { state, head, tail, abstract } = states[i];
        const job = head[0];
        const ok = safe(state);
        if (typeof ok !== "boolean") throw new TypeError("Expected predicate");
        if (!ok) {
            const trace = [];
            for (let j = i; j >= 0; j = states[j].parent) {
                trace.push({ state: states[j].state, job: states[j].head[0] });
            }
            const result = { holds: abstract ? null : false, trace: trace.reverse(),
                reason: abstract ? "refine FIFO prefix" : "unsafe state" };
            if (!abstract) return result;
            unknown ??= result;
            continue;
        }
        if (!head.length) continue;
        const rules = step(state, job);
        if (!Array.isArray(rules) || !rules.length) throw new TypeError("Missing FIFO rule");
        for (const { next, append = [] } of rules) {
            if (!Array.isArray(append) || append.some(x => typeof x !== "string")) {
                throw new TypeError("Invalid FIFO append");
            }
            const rest = head.slice(1);
            if (!tail.length) {
                if (!enqueue(next, rest.concat(append), [], abstract, i)) return { holds: null, reason: "state budget" };
                continue;
            }
            const widened = [...new Set(tail.concat(append))].sort();
            for (const letter of tail) {
                const front = rest.concat(letter);
                if (!enqueue(next, front.concat(append), [], true, i) ||
                    !enqueue(next, front, widened, true, i)) return { holds: null, reason: "state budget" };
            }
        }
    }
    if (unknown) return unknown;
    if (eventually) {
        const edges = pendingEdges.map(list => Array.from(list, to => ({ to })));
        const verdict = checkSchedule({ complete: true, states, edges }, {
            eventually: s => eventually(s.state),
        });
        if (!verdict.holds) {
            const ids = [0, ...verdict.trace.map(e => e.to)];
            const approximate = ids.some(i => states[i].abstract);
            return { ...verdict, holds: approximate ? null : false,
                reason: approximate ? "refine FIFO prefix" : verdict.reason,
                trace: ids.map(i => ({ state: states[i].state, job: states[i].head[0] })) };
        }
    }
    return { holds: true, states: states.length };
}

// A single pair of resolving functions shared across all submitted jobs.
// Control strings encode the external implementation's private state.
// Outcomes are scalar labels. An escaping throw in the then method rejects
// only while pending. A throw in another job is a separate host failure.
export function checkThenable({ initial, invoke, step, safe, requireSettlement = false, prefix, limit }) {
    const encode = (state, kind, value) => {
        if (typeof state !== "string" || typeof value !== "string") throw new TypeError("Expected string labels");
        return JSON.stringify([state, kind, value]);
    };
    return checkUnboundedQueue({
        initial: encode(initial, "pending", ""), queue: [invoke], prefix, limit,
        safe: key => safe(...JSON.parse(key)),
        eventually: requireSettlement ? key => JSON.parse(key)[1] !== "pending" : undefined,
        step(key, job) {
            const [state, kind, value] = JSON.parse(key);
            return step(state, job).map(({ next, events = [], append }) => {
                let outcome = kind, label = value, thrown = false;
                for (const [action, payload] of events) {
                    if (thrown || !["resolve", "reject", "throw"].includes(action)) throw new TypeError("Invalid settlement");
                    thrown = action === "throw";
                    if (thrown && job !== invoke) throw new TypeError("Unmodeled host throw");
                    if (outcome === "pending") {
                        outcome = action === "resolve" ? "fulfilled" : "rejected";
                        label = payload;
                    }
                }
                if (append?.includes(invoke)) throw new TypeError("Reserved invocation job");
                return { next: encode(next, outcome, label), append };
            });
        },
    });
}
