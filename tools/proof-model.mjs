import { parseArgs } from "node:util";
import { readSource, inferWorkers, inferFIFO, inferLaunch, stop } from "./proof-model-source.mjs";
import { interpret } from "./proof-model-interpreter.mjs";

// A concrete trace, a closed FIFO grammar, and a worker product have
// different quantifiers. Preserve that distinction in the public result.
export function deriveModels(file, { bin, entry, args = [], workers, shared, allBooleans = false, limit = 10000 } = {}) {
    try {
        if (!Number.isSafeInteger(limit) || limit < 1) stop(null, "Invalid model budget");
        const source = readSource(file, bin);
        if (workers !== undefined) {
            if (entry || !Array.isArray(workers) || args.length || allBooleans) stop(null, "Choose workers or an entry function");
            const model = inferWorkers(source, workers, shared, limit);
            return { status: model.graph.complete ? "modeled" : "inconclusive", ...model };
        }
        if (shared !== undefined || !Array.isArray(args)) stop(null, "Invalid entry arguments");
        if (entry === "<module>" || (!entry && !source.functions.size && source.statements.length)) {
            if (args.length || allBooleans) stop(null, "Module initialization takes no arguments");
            entry = "<module>";
            const body = { kind: "Block", children: source.statements };
            const functions = new Map(source.functions);
            functions.set(entry, { body, params: [], async: false });
            const launch = inferLaunch({ functions, statements: [] }, file, entry, bin, limit);
            if (launch) return { status: launch.graph.complete ? "modeled" : "inconclusive", ...launch };
            return { status: "modeled", ...interpret(source, entry, [], limit) };
        }
        entry ??= source.functions.size === 1 ? source.functions.keys().next().value : undefined;
        if (!entry) stop(null, "Specify the entry function");
        if (allBooleans) {
            const f = source.functions.get(entry);
            if (!f || args.length || f.node.children.filter(p => p.kind === "Parameter").some(p =>
                p.children.length !== 2 || p.children[1].kind !== "BooleanKeyword")) stop(f?.node, "Expected required Boolean parameters");
            const count = 2 ** f.params.length;
            if (count > limit) stop(f.node, "Input enumeration budget exhausted");
            const cases = [];
            let remaining = limit;
            for (let i = 0; i < count; i++) {
                const model = interpret(source, entry, f.params.map((_, j) => Math.floor(i / 2 ** j) % 2 === 1), remaining);
                remaining -= model.steps;
                cases.push(model);
            }
            return { status: "modeled", kind: "boolean-domain", entry, cases };
        }
        const launch = !args.length && inferLaunch(source, file, entry, bin, limit);
        if (launch) return { status: launch.graph.complete ? "modeled" : "inconclusive", ...launch };
        const fifo = !args.length && inferFIFO(source, entry, limit);
        if (fifo && !fifo.drains) return { status: "modeled", kind: "fifo", entry, fifo };
        const model = interpret(source, entry, args, limit);
        return { status: "modeled", ...model, fifo: fifo || undefined };
    } catch (e) {
        return { status: "inconclusive", reason: e.message ?? "Unhandled job exception", location: e.location };
    }
}

// Materialize just the requested data roots in one identity space. Allocate
// before traversing edges, so a back-edge reuses the same object or Map key.
export function modelHeap(model, roots = [model.result]) {
    if (model.kind !== "execution") throw new TypeError("Expected an execution model");
    const objects = new Map(), pending = [];
    function decode(x) {
        if (x === null || typeof x !== "object") return x;
        if (x.primitive === "undefined") return undefined;
        if (["-0", "NaN", "Infinity", "-Infinity"].includes(x.number)) return Number(x.number);
        if (objects.has(x.ref)) return objects.get(x.ref);
        const n = model.nodes[x.ref];
        if (!n || n.getters || !["record", "array", "map", "set"].includes(n.kind)) {
            throw new TypeError("Expected a data-only region");
        }
        const v = n.kind === "record" ? {} : n.kind === "array" ? new Array(n.length) :
            n.kind === "map" ? new Map() : new Set();
        objects.set(x.ref, v);
        pending.push([n, v]);
        return v;
    }
    const values = roots.map(decode);
    while (pending.length) {
        const [n, v] = pending.pop();
        if (n.kind === "map") for (const [k, item] of n.entries) v.set(decode(k), decode(item));
        if (n.kind === "set") for (const item of n.entries) v.add(decode(item));
        for (const [k, item] of Object.entries(n.fields)) {
            Object.defineProperty(v, k, { value: decode(item), enumerable: true, configurable: true, writable: true });
        }
    }
    return values;
}

if (import.meta.main) {
    try {
        const { positionals, values } = parseArgs({ allowPositionals: true, options: {
            bin: { type: "string" }, entry: { type: "string" }, args: { type: "string" },
            workers: { type: "string" }, shared: { type: "string" }, limit: { type: "string" },
            "all-booleans": { type: "boolean" },
        } });
        if (positionals.length !== 1) throw Error("Expected one TypeScript file");
        const model = deriveModels(positionals[0], {
            bin: values.bin, entry: values.entry, args: JSON.parse(values.args ?? "[]"),
            workers: values.workers?.split(","), shared: values.shared && JSON.parse(values.shared),
            limit: Number(values.limit ?? 10000),
            allBooleans: values["all-booleans"],
        });
        console.log(JSON.stringify(model));
        if (model.status !== "modeled") process.exitCode = 1;
    } catch (e) {
        console.error(e.message);
        process.exitCode = 1;
    }
}
