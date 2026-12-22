// The fork does type checking and AST construction. Never import user modules.
import { spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";
import { dirname, resolve, relative, isAbsolute } from "node:path";
import { realpathSync } from "node:fs";
import { atomicGraph, workersFinished } from "./proof-workers.mjs";
import { checkSchedule } from "./proof-schedules.mjs";
import { checkUnboundedQueue } from "./proof-fifo.mjs";

export function stop(node, reason = "Unsupported syntax") {
    const err = new Error(reason + (node ? " (" + node.kind + ")" : ""));
    if (node) err.location = { line: node.line, column: node.column };
    throw err;
}

export const kids = n => n.children.filter(c => !c.typeOnly && c.kind !== "TypeParameter");
export function name(n) {
    if (n?.kind !== "Identifier") stop(n, "Expected a simple binding");
    return n.text;
}
export function unwrap(n) {
    while (["ParenthesizedExpression", "AsExpression", "TypeAssertionExpression",
        "NonNullExpression", "SatisfiesExpression"].includes(n.kind)) {
        const c = kids(n);
        if (c.length !== 1) stop(n);
        n = c[0];
    }
    return n;
}

export function signature(n) {
    const args = kids(n).filter(c => !["ExportKeyword", "DefaultKeyword", "EqualsGreaterThanToken"].includes(c.kind));
    const async = args[0]?.kind === "AsyncKeyword";
    if (async) args.shift();
    const id = ["FunctionDeclaration", "MethodDeclaration", "GetAccessor"].includes(n.kind) ? name(args.shift()) : undefined;
    const body = args.pop();
    if (!body || (n.kind !== "ArrowFunction" && body.kind !== "Block")) stop(n, "Missing function body");
    const params = args.map(p => {
        const list = kids(p).filter(x => x.kind !== "QuestionToken");
        if (p.kind !== "Parameter" || list.length !== 1 || list[0].text === "this") stop(p, "Unsupported parameter");
        return name(list[0]);
    });
    return { id, params, body, async, node: n };
}

export function readSource(file, bin) {
    const exe = bin ?? fileURLToPath(new URL("../target/debug/tsrs" + (process.platform === "win32" ? ".exe" : ""), import.meta.url));
    const out = spawnSync(exe, ["--proof", "--proof-model-ast", file], { encoding: "utf8", maxBuffer: 64 << 20 });
    if (out.error) throw out.error;
    if (out.status !== 0) stop(null, out.stderr.trim() || "TypeScript check failed");
    const tree = JSON.parse(out.stdout);
    if (tree.schema !== 1) stop(null, "Incompatible model tree schema");
    const functions = new Map(), statements = [];
    for (const n of tree.body) {
        if (["InterfaceDeclaration", "TypeAliasDeclaration", "EmptyStatement"].includes(n.kind)) continue;
        if (n.kind === "FunctionDeclaration") {
            const f = signature(n);
            if (functions.has(f.id)) stop(n, "Duplicate function");
            functions.set(f.id, f);
        } else statements.push(n);
    }
    return { functions, statements };
}

// Queue-only recursion gives a finite alphabet even for growing queues.
// Accept only unconditional registrations of closed callbacks.
export function inferFIFO(source, entry, limit) {
    const functions = new Map(source.functions);
    if (source.statements.length || functions.has("queueMicrotask")) return null;
    const rules = new Map(), todo = [entry];
    while (todo.length) {
        const id = todo.pop();
        if (rules.has(id)) continue;
        const f = functions.get(id);
        if (!f || f.async || f.params.length) return null;
        const append = [];
        const block = f.body.kind === "Block";
        for (const stmt of block ? kids(f.body) : [f.body]) {
            if (block && stmt.kind !== "ExpressionStatement") return null;
            const call = block ? kids(stmt)[0] : stmt;
            if (call.kind !== "CallExpression") return null;
            const [fn, arg, ...rest] = kids(call);
            if (fn.kind !== "Identifier" || fn.text !== "queueMicrotask" || rest.length || !arg) return null;
            let label = arg.text;
            if (arg.kind === "ArrowFunction") {
                label = "@" + arg.line + ":" + arg.column;
                functions.set(label, signature(arg));
            } else if (arg.kind !== "Identifier" || !functions.has(label)) return null;
            append.push(label);
            todo.push(label);
        }
        rules.set(id, append);
    }
    // A reachable cycle in this deterministic substitution system produces
    // an infinite lineage. Every job has finitely many children and FIFO
    // eventually reaches every element already present.
    const counts = new Map(), reverse = new Map(), ready = [];
    for (const [id, children] of rules) {
        counts.set(id, children.length);
        if (!children.length) ready.push(id);
        for (const child of children) {
            if (!reverse.has(child)) reverse.set(child, []);
            reverse.get(child).push(id);
        }
    }
    while (ready.length) {
        const child = ready.pop();
        for (const id of reverse.get(child) ?? []) {
            counts.set(id, counts.get(id) - 1);
            if (!counts.get(id)) ready.push(id);
        }
    }
    const drains = counts.get(entry) === 0;
    const queue = rules.get(entry);
    const analysis = checkUnboundedQueue({ initial: entry, queue, limit,
        step: (_, job) => [{ next: job, append: rules.get(job) }], safe: () => true });
    return { queue, rules: Object.fromEntries(rules), drains, abstractStates: analysis.states ?? null };
}

function operand(node, registers) {
    const n = unwrap(node);
    if (n.kind === "NumericLiteral") return Number(n.text);
    if (n.kind === "PrefixUnaryExpression" && n.op === "MinusToken" && kids(n)[0].kind === "NumericLiteral") {
        return -Number(kids(n)[0].text);
    }
    if (n.kind === "Identifier" && registers.has(n.text)) return n.text;
    stop(n, "Expected a number or an earlier atomic result");
}

export function inferWorkers(source, workers, shared, limit) {
    if (source.statements.length || source.functions.has("Atomics")) stop(source.statements[0], "Expected closed worker functions");
    if (!Array.isArray(shared) || !shared.every(x => Number.isInteger(x) && (x | 0) === x)) stop(null, "Expected initial Int32 words");
    const agents = Object.create(null);
    if (!workers.length) stop(null, "Select worker functions");
    for (const id of workers) {
        const f = source.functions.get(id);
        if (!f || f.async || f.params.length !== 1 || f.params[0] === "Atomics") stop(f?.node, "Expected a synchronous worker with a single shared view");
        const param = kids(f.node).find(n => n.kind === "Parameter");
        const type = param.children.find(n => n.kind === "TypeReference");
        const view = f.view ?? (type && name(type.children[0]));
        if (!["Int32Array", "Uint32Array", "Int16Array", "Uint16Array", "Int8Array", "Uint8Array"].includes(view)) {
            stop(param, "Expected an integer typed array view");
        }
        const registers = new Set(), program = [];
        for (const stmt of kids(f.body)) {
            let call, into;
            if (stmt.kind === "VariableStatement") {
                const [list] = kids(stmt);
                if (list.kind !== "VariableDeclarationList" || list.text === "unsupported" || kids(list).length !== 1) stop(stmt);
                const [binding, expr, ...extra] = kids(kids(list)[0]);
                into = name(binding);
                if (!expr || extra.length || [f.params[0], "Atomics"].includes(into)) stop(stmt);
                call = unwrap(expr);
            } else if (stmt.kind === "ExpressionStatement") call = unwrap(kids(stmt)[0]);
            else stop(stmt, "Expected an atomic instruction");
            if (call.kind !== "CallExpression") stop(call);
            const [access, array, position, ...args] = kids(call);
            if (access.kind !== "PropertyAccessExpression" || kids(access).length !== 2 ||
                name(kids(access)[0]) !== "Atomics" || name(array) !== f.params[0] || !position) stop(call, "Expected Atomics on the shared argument");
            const index = operand(position, registers);
            if (!Number.isSafeInteger(index) || index < 0 || (index + 1) * globalThis[view].BYTES_PER_ELEMENT > shared.length * 4) {
                stop(position, "Invalid index for the supplied shared buffer");
            }
            const op = name(kids(access)[1]);
            if (!["load", "store", "add", "sub", "and", "or", "xor", "exchange", "compareExchange", "wait", "notify"].includes(op)) {
                stop(access, "Unsupported atomic operation");
            }
            program.push({ op, view, index, args: args.map(a => operand(a, registers)), into,
                line: stmt.line });
            if (into) registers.add(into);
        }
        let label = id;
        for (let i = 2; Object.hasOwn(agents, label); i++) label = id + "#" + i;
        agents[label] = program;
    }
    const graph = atomicGraph({ agents, shared, limit });
    const completion = checkSchedule(graph, { done: workersFinished });
    return { kind: "workers", agents, shared, graph, completion };
}

function declaration(stmt) {
    const [list] = kids(stmt);
    if (stmt.kind !== "VariableStatement" || list.kind !== "VariableDeclarationList" ||
        list.text !== "const" || kids(list).length !== 1) stop(stmt, "Expected one const declaration");
    const [binding, expr, ...extra] = kids(kids(list)[0]);
    if (extra.length || !expr) stop(stmt);
    return [name(binding), unwrap(expr)];
}

function member(node, base, property) {
    if (node?.kind !== "PropertyAccessExpression") return false;
    const [obj, key, ...rest] = kids(node);
    return !rest.length && obj.kind === "Identifier" && obj.text === base && name(key) === property;
}

function messageProgram(source) {
    const [stmt] = source.statements;
    if (source.functions.size || source.statements.length !== 1 || stmt.kind !== "ExpressionStatement") {
        stop(stmt, "Expected a single worker message handler");
    }
    const [assignment] = kids(stmt);
    const [target, op, rhs] = kids(assignment);
    if (assignment.kind !== "BinaryExpression" || op.kind !== "EqualsToken" ||
        !(member(target, "self", "onmessage") || (target.kind === "Identifier" && target.text === "onmessage")) ||
        !["ArrowFunction", "FunctionExpression"].includes(rhs.kind)) stop(assignment, "Unsupported worker registration");
    const f = signature(rhs);
    if (f.async || f.params.length !== 1 || f.body.kind !== "Block" || f.params[0] === "Atomics") stop(rhs);
    const [init, ...body] = kids(f.body);
    if (!init) stop(rhs);
    const [binding, ctor] = declaration(init);
    const [view, buffer, ...rest] = kids(ctor);
    if (ctor.kind !== "NewExpression" || rest.length || !member(buffer, f.params[0], "data") ||
        name(view) === f.params[0] || name(view) === binding) stop(ctor, "Expected a view over the posted buffer");
    return { ...f, params: [binding], view: name(view), body: { ...f.body, children: body } };
}

// A closed launcher posts one shared buffer to each module worker. Before
// the first post there are no writes. Each worker may start arbitrarily late.
export function inferLaunch(source, file, entry, bin, limit) {
    const f = source.functions.get(entry);
    if (!f || f.params.length || f.async || source.statements.length) return null;
    const statements = kids(f.body);
    if (!statements.some(n => n.kind === "VariableStatement" &&
        kids(n).some(l => l.kind === "VariableDeclarationList" && kids(l).some(d =>
            kids(d)[1]?.kind === "NewExpression" && kids(kids(d)[1])[0]?.text === "Worker")))) return null;
    const root = dirname(realpathSync(file)), launches = new Map(), posted = new Set();
    const reserved = new Set(["Worker", "SharedArrayBuffer", "URL"]);
    for (const id of source.functions.keys()) if (reserved.has(id)) stop(f.node, "Shadowed worker constructor");
    let shared, memory;
    for (const stmt of statements) {
        if (stmt.kind === "VariableStatement") {
            const [id, expr] = declaration(stmt);
            if (reserved.has(id) || expr.kind !== "NewExpression") stop(stmt);
            const [ctor, arg, options, ...extra] = kids(expr);
            if (name(ctor) === "SharedArrayBuffer" && !shared && arg?.kind === "NumericLiteral" && !options) {
                const bytes = Number(arg.text);
                if (!Number.isSafeInteger(bytes) || bytes % 4 || bytes > 4 * limit) stop(arg, "Invalid shared memory size or budget");
                memory = id;
                shared = Array(bytes / 4).fill(0);
                continue;
            }
            if (name(ctor) !== "Worker" || arg?.kind !== "NewExpression" || extra.length ||
                options?.kind !== "ObjectLiteralExpression" || kids(options).length !== 1) stop(stmt, "Expected a module Worker");
            const [type] = kids(options);
            const [key, val] = kids(type);
            if (type.kind !== "PropertyAssignment" || name(key) !== "type" || val.kind !== "StringLiteral" || val.text !== "module") stop(type);
            const [url, path, base, ...more] = kids(arg);
            if (name(url) !== "URL" || path?.kind !== "StringLiteral" || !/^\.\/[a-zA-Z0-9_./-]+\.ts$/.test(path.text) ||
                base?.kind !== "PropertyAccessExpression" || kids(base)[0].kind !== "MetaProperty" ||
                kids(base)[0].children[0]?.text !== "meta" || name(kids(base)[1]) !== "url" || more.length) stop(arg, "Expected a local TypeScript worker URL");
            const child = realpathSync(resolve(root, path.text));
            const rel = relative(root, child);
            if (isAbsolute(rel) || rel.startsWith("..")) stop(path, "Worker outside launcher directory");
            launches.set(id, child);
        } else {
            const call = kids(stmt)[0];
            if (stmt.kind !== "ExpressionStatement" || call?.kind !== "CallExpression") stop(stmt);
            const [access, arg, ...rest] = kids(call);
            if (access.kind !== "PropertyAccessExpression") stop(access);
            const id = name(kids(access)[0]);
            if (!member(access, id, "postMessage") || !launches.has(id) || posted.has(id) ||
                !memory || name(arg) !== memory || rest.length) stop(stmt, "Expected one post of the shared buffer");
            posted.add(id);
        }
    }
    if (posted.size !== launches.size) stop(f.node, "Worker without a message");
    const functions = new Map(), cache = new Map();
    for (const [id, child] of launches) {
        if (!cache.has(child)) cache.set(child, messageProgram(readSource(child, bin)));
        functions.set(id, cache.get(child));
    }
    return inferWorkers({ statements: [], functions }, [...posted], shared, limit);
}
