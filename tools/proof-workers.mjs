import { scheduleGraph } from "./proof-schedules.mjs";

// Each operation is one scheduling point. Never block the host thread:
// a matching wait removes the agent until an explicit FIFO notification.
export function atomicGraph({ shared, agents, limit }) {
    const jobs = Object.create(null), initial = {}, workers = [], tasks = [];
    const views = new Map([Int8Array, Uint8Array, Int16Array, Uint16Array,
        Int32Array, Uint32Array, BigInt64Array, BigUint64Array].map(t => [t.name, t]));
    const actions = new Set(["load", "store", "add", "sub", "and", "or", "xor",
        "exchange", "compareExchange", "wait", "notify"]);
    for (const [agent, program] of Object.entries(agents)) {
        if (!Array.isArray(program)) throw new TypeError("Expected instruction list");
        workers.push(agent);
        if (program.length) tasks.push([agent, JSON.stringify([agent, 0])]);
        for (const [pc, instruction] of program.entries()) {
            const { op, index, view = "Int32Array", args = [], into } = instruction;
            const Type = views.get(view);
            if (!Type || !actions.has(op) || !Number.isSafeInteger(index) || index < 0 ||
                !Array.isArray(args) || (into !== undefined && typeof into !== "string")) {
                throw new TypeError("Invalid atomic instruction");
            }
            const here = JSON.stringify([agent, pc]);
            const next = pc + 1 < program.length ? JSON.stringify([agent, pc + 1]) : null;
            const slot = name => JSON.stringify([agent, name]);
            const result = into === undefined ? null : slot(into);
            jobs[here] = (vars, { memory, post }) => {
                const width = Type.BYTES_PER_ELEMENT;
                const array = new Type(memory.buffer, 0, Math.floor(memory.byteLength / width));
                if (index >= array.length) throw new RangeError("Address outside shared memory");
                const operands = args.map(value => {
                    if (typeof value === "number" || typeof value === "bigint") return value;
                    if (typeof value !== "string" || !Object.hasOwn(vars, slot(value))) {
                        throw new TypeError("Expected a numeric literal or initialized register");
                    }
                    return vars[slot(value)];
                });
                let value;
                if (op === "wait" || op === "notify") {
                    if (Type !== Int32Array && Type !== BigInt64Array) throw new TypeError("Invalid wait view");
                    const key = "wait:" + index * width;
                    const list = JSON.parse(vars[key] ?? "[]");
                    if (op === "wait") {
                        if (operands.length !== 1) throw new TypeError("Expected an indefinite wait");
                        if (Atomics.load(array, index) === Type.of(operands[0])[0]) {
                            list.push([agent, next, result]);
                            vars[key] = JSON.stringify(list);
                            return;
                        }
                        value = "not-equal";
                    } else {
                        const count = operands[0] ?? Infinity;
                        if (operands.length > 1 || typeof count !== "number") throw new TypeError("Invalid wake count");
                        const wake = list.splice(0, Math.max(0, Math.trunc(count)));
                        value = wake.length;
                        for (const [name, continuation, dest] of wake) {
                            if (dest !== null) vars[dest] = "ok";
                            if (continuation !== null) post(name, continuation);
                        }
                        if (list.length) vars[key] = JSON.stringify(list);
                        else delete vars[key];
                    }
                } else {
                    const arity = op === "load" ? 0 : op === "compareExchange" ? 2 : 1;
                    if (operands.length !== arity) throw new TypeError("Wrong number of atomic operands");
                    value = Atomics[op](array, index, ...operands);
                }
                if (result !== null) vars[result] = value;
                if (next !== null) post(agent, next);
            };
        }
    }
    return scheduleGraph({ initial, jobs, tasks, workers, shared, limit });
}

export function atomicRegister(state, agent, register) {
    return state.vars[JSON.stringify([agent, register])];
}

export function workersFinished(state) {
    return !Object.keys(state.queues).length && !Object.keys(state.vars).some(k => k.startsWith("wait:"));
}
