// Concrete host for @collections functions with @schedule. Create a fresh
// queue per invocation. Both inputs are inert arrays of source names.
export function taskQueue({ order = [], events = [] } = {}) {
    const choices = [...order];
    const stream = [...events];
    const queues = new Map(), handlers = new Map(), microtasks = [];
    let draining = false;
    let outcome, settled = false;
    function completion() {
        return outcome ??= Promise.withResolvers();
    }
    return Object.freeze({
        resolveWhen(condition, value) { if (condition) { completion().resolve(value); settled = true; } },
        rejectWhen(condition) { if (condition) { completion().reject(null); settled = true; } },
        result() { return completion().promise; },
        post(source, callback) {
            if (!queues.has(source)) queues.set(source, []);
            queues.get(source).push(callback);
        },
        microtask(callback) { microtasks.push(callback); },
        on(source, callback) {
            if (handlers.has(source)) throw new Error("Duplicate event source");
            handlers.set(source, callback);
        },
        drain() {
            if (draining) throw new Error("Cannot reenter drain");
            draining = true;
            try {
                let step = 0;
                while (microtasks.length || queues.size) {
                    if (microtasks.length) {
                        const job = microtasks.shift();
                        job();
                        continue;
                    }
                    const source = choices[step++] ?? queues.keys().next().value;
                    const pending = queues.get(source);
                    if (!pending) throw new Error("Source is not ready");
                    const job = pending.shift();
                    if (pending.length === 0) queues.delete(source);
                    job();
                }
            } finally {
                draining = false;
            }
        },
        untilSettled() {
            if (draining) throw new Error("Cannot reenter dispatch");
            draining = true;
            try {
                let step = 0;
                while (!settled) {
                    const source = stream[step++] ?? handlers.keys().next().value;
                    const job = handlers.get(source);
                    if (!job) throw new Error("Unknown event source");
                    job();
                }
            } finally {
                draining = false;
            }
        },
        run() {
            for (const source of stream) {
                const job = handlers.get(source);
                if (!job) throw new Error("Unknown event source");
                job();
            }
        },
    });
}
