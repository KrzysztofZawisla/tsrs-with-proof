// A bounded interpreter over checked syntax. User functions are data, never
// JavaScript call targets. Only the internal scheduler runs native callbacks.
import { kids, name, signature, stop, unwrap } from "./proof-model-source.mjs";
import { types } from "node:util";

class Thrown {
    constructor(value) { this.value = value; }
}
class Returned {
    constructor(value) { this.value = value; }
}
const uninitialized = Symbol("uninitialized");
const ref = value => value !== null && typeof value === "object";
const arrayMethods = new Set(["push", "pop", "shift", "unshift", "at", "includes", "indexOf"]);

export function interpret(source, entry, args, limit) {
    const ids = new Map(), meta = new Map(), events = [], jobs = [], promises = [];
    let steps = 0, index = 0;
    const tick = n => { if (++steps > limit) stop(n, "Model step budget exhausted"); };
    function allocate(kind, node, extra = {}) {
        const value = kind === "array" ? [] : Object.create(null);
        ids.set(value, ids.size + 1);
        meta.set(value, { kind, line: node?.line, ...extra });
        return value;
    }
    function encode(v) {
        if (ref(v)) return { ref: ids.get(v) };
        if (v === undefined) return { primitive: "undefined" };
        if (typeof v === "number" && (!Number.isFinite(v) || Object.is(v, -0))) {
            return { number: Object.is(v, -0) ? "-0" : String(v) };
        }
        return v;
    }
    function log(kind, node, data) { events.push({ kind, line: node?.line, ...data }); }
    const inputs = new Map();
    function copy(x) {
        if (!ref(x)) {
            if (!["undefined", "boolean", "string", "number"].includes(typeof x) && x !== null) stop(null, "Expected plain input data");
            return x;
        }
        if (inputs.has(x)) return inputs.get(x);
        if (types.isProxy(x) || !Object.isExtensible(x)) stop(null, "Expected ordinary extensible inputs");
        if (types.isMap(x) || types.isSet(x)) {
            const map = types.isMap(x);
            if (Reflect.ownKeys(x).length || Object.getPrototypeOf(x) !== (map ? Map.prototype : Set.prototype)) {
                stop(null, "Expected standard collection input");
            }
            const data = map ? new Map() : new Set();
            const out = allocate(map ? "map" : "set", null, { data });
            inputs.set(x, out);
            if (map) for (const [k,v] of x) data.set(copy(k), copy(v));
            else for (const v of x) data.add(copy(v));
            return out;
        }
        const array = Array.isArray(x);
        if (Object.getPrototypeOf(x) !== (array ? Array.prototype : Object.prototype)) stop(null, "Expected plain inputs");
        const out = allocate(array ? "array" : "record");
        inputs.set(x, out);
        for (const k of Reflect.ownKeys(x)) {
            if (array && k === "length" && Object.getOwnPropertyDescriptor(x, k).writable) continue;
            const d = Object.getOwnPropertyDescriptor(x, k);
            if (typeof k !== "string" || !Object.hasOwn(d, "value") || !d.enumerable || !d.writable || !d.configurable) stop(null, "Unsupported input descriptor");
            Object.defineProperty(out, k, { value: copy(d.value), writable: true, enumerable: true, configurable: true });
        }
        if (array) out.length = x.length;
        return out;
    }
    const input = args.map(copy);
    function enqueue(kind, node, run) {
        tick(node);
        const id = jobs.length;
        jobs.push({ kind, node, run });
        log("enqueue", node, { id, job: kind });
    }
    const callable = x => meta.get(x)?.kind === "function";
    const native = run => allocate("function", null, { run });
    function promise(node) {
        const value = allocate("promise", node, { state: "pending", reactions: [] });
        promises.push(value);
        return value;
    }
    function settle(p, state, value, node) {
        const m = meta.get(p);
        if (m.state !== "pending") stop(node, "Invalid promise state");
        Object.assign(m, { state, value });
        log(state, node, { promise: encode(p), value: encode(value) });
        for (const fire of m.reactions) fire();
        m.reactions.length = 0;
    }
    function subscribe(p, node, onValue, onError) {
        const m = meta.get(p);
        const fire = () => enqueue("reaction", node, () => {
            (m.state === "fulfilled" ? onValue : onError)(m.value);
        });
        if (m.state === "pending") m.reactions.push(fire);
        else fire();
    }
    function attempt(run, reject) {
        try { return run(); }
        catch (err) {
            if (!(err instanceof Thrown)) throw err;
            reject(err.value);
        }
    }
    function resolvers(p, node) {
        let used = false;
        const once = action => v => {
            if (used) { log("ignored", node, { promise: encode(p), value: encode(v) }); return; }
            used = true;
            action(v);
        };
        return [once(v => adopt(p, v, node)), once(v => settle(p, "rejected", v, node))];
    }
    function adopt(p, v, node) {
        if (p === v) stop(node, "Promise self-resolution requires a TypeError model");
        const reject = e => settle(p, "rejected", e, node);
        if (ref(v)) {
            if (meta.get(v).kind === "promise") {
                enqueue("adopt-promise", node, () => subscribe(v, node, x => adopt(p, x, node), reject));
                return;
            }
            let method;
            try { method = get(v, "then", node); }
            catch (e) { if (!(e instanceof Thrown)) throw e; reject(e.value); return; }
            if (callable(method)) {
                log("thenable", node, { object: encode(v), promise: encode(p) });
                enqueue("adopt-thenable", node, () => {
                    const [yes, no] = resolvers(p, node);
                    attempt(() => invoke(method, [native(yes), native(no)], v, node), no);
                });
                return;
            }
        }
        settle(p, "fulfilled", v, node);
    }
    function resolved(x, n) {
        if (meta.get(x)?.kind === "promise") return x;
        const p = promise(n);
        adopt(p, x, n);
        return p;
    }
    function chain(p, ok, fail, n) {
        const result = promise(n);
        const [yes, no] = resolvers(result, n);
        const handler = (cb, fallback) => x => {
            if (!callable(cb)) return fallback(x);
            attempt(() => yes(invoke(cb, [x], undefined, n)), no);
        };
        subscribe(p, n, handler(ok, yes), handler(fail, no));
        return result;
    }
    function combine(kind, inputs, n) {
        if (!Array.isArray(inputs)) stop(n, "Expected an array of promise inputs");
        const p = promise(n), [yes, no] = resolvers(p, n);
        const output = allocate("array", n);
        let pending = 0;
        if (!inputs.length && kind !== "race") {
            if (kind === "any") stop(n, "AggregateError is outside the data model");
            yes(output);
        }
        for (let i = 0; i < inputs.length; i++) {
            tick(n);
            // A then getter can change the input array during iteration.
            pending++;
            const finish = failed => value => {
                if (kind === "race") return (failed ? no : yes)(value);
                if (kind === "any") {
                    if (!failed) return yes(value);
                    if (--pending === 0) stop(n, "AggregateError is outside the data model");
                    return;
                }
                if (kind === "all" && failed) return no(value);
                if (kind === "allSettled") {
                    const item = allocate("record", n);
                    item.status = failed ? "rejected" : "fulfilled";
                    item[failed ? "reason" : "value"] = value;
                    output[i] = item;
                } else output[i] = value;
                if (--pending === 0) yes(output);
            };
            const current = resolved(inputs[i], n);
            subscribe(current, n, finish(false), finish(true));
        }
        return p;
    }

    const globals = new Map(), builtins = new Map();
    function define(env, key, value, constant = true) { env.set(key, { value, constant }); }
    const PromiseClass = allocate("builtin"), ObjectClass = allocate("builtin");
    const MapClass = allocate("builtin"), SetClass = allocate("builtin");
    define(builtins, "Map", MapClass);
    define(builtins, "Set", SetClass);
    define(builtins, "Promise", PromiseClass);
    define(builtins, "Object", ObjectClass);
    define(builtins, "undefined", undefined);
    define(builtins, "NaN", NaN);
    define(builtins, "Infinity", Infinity);
    define(builtins, "queueMicrotask", native(fn => {
        if (!callable(fn)) stop(null, "Expected a microtask callback");
        const node = meta.get(fn).node;
        enqueue("microtask", node, () => { invoke(fn, [], undefined, node); });
    }));
    const scope = [globals, builtins];
    function cell(env, node) {
        const id = name(node);
        for (const map of env) {
            if (map.has(id)) {
                const binding = map.get(id);
                if (binding.value === uninitialized) stop(node, "Access before initialization");
                return binding;
            }
        }
        stop(node, "Unknown binding " + id);
    }
    function closure(n, env, self) {
        return allocate("function", n, { ...signature(n), env, self });
    }
    function invoke(fn, values, receiver, site) {
        tick(site);
        if (!callable(fn)) stop(site, "Expected a modeled callable");
        const f = meta.get(fn);
        if (f.run) return f.run(...values);
        const local = new Map();
        f.params.forEach((key, i) => define(local, key, values[i], false));
        const self = f.node.kind === "ArrowFunction" ? f.self : receiver;
        const iterator = evaluate(f.body, [local, ...f.env], self);
        const result = f.async ? promise(f.node) : undefined;
        function resume(value, failed = false) {
            let item;
            try { item = failed ? iterator.throw(new Thrown(value)) : iterator.next(value); }
            catch (completion) {
                if (completion instanceof Returned) item = { done: true, value: completion.value };
                else if (result && completion instanceof Thrown) {
                    settle(result, "rejected", completion.value, f.node);
                    return;
                } else throw completion;
            }
            if (item.done) {
                if (result) adopt(result, item.value, f.node);
                return item.value;
            }
            if (!result) stop(f.node, "Unexpected suspension");
            subscribe(item.value.promise, item.value.node, x => resume(x), e => resume(e, true));
        }
        const value = resume();
        return result ?? value;
    }
    function get(obj, key, n) {
        if (typeof obj === "string" && key === "length") return obj.length;
        const info = meta.get(obj);
        if (info?.kind === "map" || info?.kind === "set") {
            if (key === "size") return info.data.size;
            if (key === "then") return undefined;
        }
        if (!info || !["array", "record", "function"].includes(info.kind)) stop(n, "Unsupported property read");
        if (key === "__proto__") stop(n, "Prototype access");
        if (info.getters?.has(key)) return invoke(info.getters.get(key), [], obj, n);
        if (Object.hasOwn(obj, key)) return obj[key];
        if (key in Object.prototype || (info.kind === "array" && key in Array.prototype) ||
            (info.kind === "function" && key !== "then")) stop(n, "Unsupported inherited field " + key);
        return undefined;
    }
    function put(obj, key, value, n) {
        const m = meta.get(obj);
        if (!["record", "array"].includes(m?.kind) || m.getters?.has(key) || key === "__proto__") stop(n, "Unsupported write");
        obj[key] = value;
        log("write", n, { object: encode(obj), key, value: encode(value) });
        return value;
    }
    function* access(n, env, self) {
        if (n.kind === "Identifier") {
            const c = cell(env, n);
            return { get: () => c.value, set(x) {
                if (c.constant) stop(n, "Assignment to constant");
                c.value = x;
                return x;
            } };
        }
        const [base, prop, ...rest] = kids(n);
        if (rest.length || !["ElementAccessExpression", "PropertyAccessExpression"].includes(n.kind)) stop(n);
        const obj = yield* evaluate(base, env, self);
        const k = n.kind === "ElementAccessExpression" ? yield* evaluate(prop, env, self) : name(prop);
        if (ref(k)) stop(n, "Effectful key conversion");
        const key = String(k);
        return { obj, key, get: () => get(obj, key, n), set: x => put(obj, key, x, n) };
    }
    function op(k, a, b, n) {
        if (k === "EqualsEqualsEqualsToken") return a === b;
        if (k === "ExclamationEqualsEqualsToken") return a !== b;
        if (ref(a) || ref(b)) stop(n, "Object coercion");
        switch (k) {
            case "PlusToken": return a + b;
            case "MinusToken": return a - b;
            case "AsteriskToken": return a * b;
            case "SlashToken": return a / b;
            case "PercentToken": return a % b;
            case "LessThanToken": return a < b;
            case "LessThanEqualsToken": return a <= b;
            case "GreaterThanToken": return a > b;
            case "GreaterThanEqualsToken": return a >= b;
            default: stop(n, "Unsupported operator " + k);
        }
    }
    function declare(statements, env, self) {
        for (const n of statements) {
            if (n.kind === "FunctionDeclaration") {
                const f = closure(n, env, self);
                define(env[0], meta.get(f).id, f, false);
            }
            if (n.kind !== "VariableStatement") continue;
            const list = kids(n).find(c => c.kind === "VariableDeclarationList");
            if (!list || list.text === "unsupported" || kids(n).some(c => ![list.kind, "ExportKeyword"].includes(c.kind))) stop(n, "Expected let or const");
            for (const d of kids(list)) {
                const key = name(kids(d)[0]);
                define(env[0], key, uninitialized, list.text === "const");
            }
        }
    }
    function* evaluate(n, env, self) {
        tick(n);
        n = unwrap(n);
        const children = kids(n);
        const [a, b, c] = children;
        const ev = child => evaluate(child, env, self);
        switch (n.kind) {
            case "Block": {
                const inner = [new Map(), ...env];
                declare(children, inner, self);
                for (const s of children) yield* evaluate(s, inner, self);
                return;
            }
            case "FunctionDeclaration": case "EmptyStatement": case "TypeAliasDeclaration": case "InterfaceDeclaration": return;
            case "VariableStatement": {
                const list = children.find(x => x.kind === "VariableDeclarationList");
                for (const d of kids(list)) {
                    const [id, value, ...rest] = kids(d);
                    if (rest.length) stop(d);
                    env[0].get(name(id)).value = value ? yield* ev(value) : undefined;
                }
                return;
            }
            case "ExpressionStatement": yield* ev(a); return;
            case "ReturnStatement": throw new Returned(a ? yield* ev(a) : undefined);
            case "ThrowStatement": throw new Thrown(yield* ev(a));
            case "IfStatement": {
                const arm = (yield* ev(a)) ? b : c;
                if (arm) yield* ev(arm);
                return;
            }
            case "WhileStatement": while (yield* ev(a)) yield* ev(b); return;
            case "ForOfStatement": {
                if (children.length !== 3 || a.kind !== "VariableDeclarationList" ||
                    !["let", "const"].includes(a.text) || kids(a).length !== 1) stop(n, "Expected a synchronous lexical loop");
                const key = name(kids(kids(a)[0])[0]);
                const initial = new Map();
                define(initial, key, uninitialized);
                const collection = yield* evaluate(b, [initial, ...env], self);
                const m = meta.get(collection);
                if (!["array", "map", "set"].includes(m?.kind)) stop(b, "Unsupported iterator");
                // Native collection iterators see edits during traversal.
                for (const item of m.data ?? collection) {
                    tick(n);
                    const local = new Map();
                    const value = m.kind === "map" ? allocate("array", n) : item;
                    if (m.kind === "map") value.push(item[0], item[1]);
                    define(local, key, value, a.text === "const");
                    yield* evaluate(c, [local, ...env], self);
                }
                return;
            }
            case "ForStatement": {
                if (children.length !== 4 || a.kind !== "VariableDeclarationList" || a.text !== "let" ||
                    kids(a).length !== 1) stop(n, "Expected a full for loop with one let counter");
                const [binding, init, ...extra] = kids(kids(a)[0]);
                if (!init || extra.length) stop(a);
                const key = name(binding);
                let local = new Map();
                define(local, key, uninitialized, false);
                local.get(key).value = yield* evaluate(init, [local, ...env], self);
                const next = () => { local = new Map([[key, { ...local.get(key) }]]); };
                next();
                while (yield* evaluate(b, [local, ...env], self)) {
                    yield* evaluate(children[3], [local, ...env], self);
                    // A queued closure retains the previous iteration's cell.
                    next();
                    yield* evaluate(c, [local, ...env], self);
                }
                return;
            }
            case "TryStatement": {
                const handler = b.kind === "CatchClause" ? b : null;
                let completion;
                try { yield* ev(a); } catch (e) { completion = e; }
                if (handler && completion instanceof Thrown) {
                    const body = kids(handler), local = new Map();
                    if (body.length === 2) define(local, name(kids(body[0])[0]), completion.value, false);
                    completion = undefined;
                    try { yield* evaluate(body.at(-1), [local, ...env], self); } catch (e) { completion = e; }
                }
                // A user finally can replace a JS completion, never a model error.
                if (completion && !(completion instanceof Thrown || completion instanceof Returned)) throw completion;
                const last = handler ? c : b;
                if (last) yield* ev(last);
                if (completion) throw completion;
                return;
            }
            case "ConditionalExpression": return yield* ev((yield* ev(a)) ? c : children[4]);
            case "Identifier": return cell(env, n).value;
            case "ThisKeyword": return self;
            case "NumericLiteral": return Number(n.text);
            case "StringLiteral": return n.text;
            case "TrueKeyword": return true;
            case "FalseKeyword": return false;
            case "NullKeyword": return null;
            case "FunctionExpression": case "ArrowFunction": return closure(n, env, self);
            case "ObjectLiteralExpression": {
                const getters = new Map(), obj = allocate("record", n, { getters });
                for (const p of children) {
                    const [keyNode, init] = kids(p).filter(x => x.kind !== "AsyncKeyword");
                    const key = keyNode?.kind === "StringLiteral" ? keyNode.text : name(keyNode);
                    if (key === "__proto__" || Object.hasOwn(obj, key) || getters.has(key)) stop(p, "Unsupported property");
                    if (p.kind === "PropertyAssignment") obj[key] = yield* ev(init);
                    else if (p.kind === "ShorthandPropertyAssignment" && !init) obj[key] = yield* ev(keyNode);
                    else if (p.kind === "MethodDeclaration") obj[key] = closure(p, env, self);
                    else if (p.kind === "GetAccessor") getters.set(key, closure(p, env, self));
                    else stop(p);
                }
                return obj;
            }
            case "ArrayLiteralExpression": {
                const obj = allocate("array", n);
                for (const el of children) obj.push(yield* ev(el));
                return obj;
            }
            case "ElementAccessExpression": case "PropertyAccessExpression":
                return (yield* access(n, env, self)).get();
            case "BinaryExpression": {
                if (["EqualsToken", "PlusEqualsToken", "MinusEqualsToken", "AsteriskEqualsToken"].includes(b.kind)) {
                    const loc = yield* access(unwrap(a), env, self);
                    if (b.kind === "EqualsToken") return loc.set(yield* ev(c));
                    return loc.set(op(b.kind.replace("EqualsToken", "Token"), loc.get(), yield* ev(c), n));
                }
                const value = yield* ev(a);
                if (b.kind === "AmpersandAmpersandToken") return value && (yield* ev(c));
                if (b.kind === "BarBarToken") return value || (yield* ev(c));
                if (b.kind === "QuestionQuestionToken") return value ?? (yield* ev(c));
                return op(b.kind, value, yield* ev(c), n);
            }
            case "PrefixUnaryExpression": case "PostfixUnaryExpression": {
                if (["PlusPlusToken", "MinusMinusToken"].includes(n.op)) {
                    const loc = yield* access(unwrap(a), env, self);
                    const before = loc.get();
                    if (ref(before)) stop(n, "Object coercion");
                    const after = loc.set(Number(before) + (n.op === "PlusPlusToken" ? 1 : -1));
                    return n.kind === "PrefixUnaryExpression" ? after : Number(before);
                }
                const v = yield* ev(a);
                if (n.op === "ExclamationToken") return !v;
                if (!ref(v) && n.op === "MinusToken") return -v;
                if (!ref(v) && n.op === "PlusToken") return +v;
                stop(n);
                break;
            }
            case "AwaitExpression": return yield { promise: resolved(yield* ev(a), n), node: n };
            case "NewExpression": case "CallExpression": {
                const target = unwrap(a);
                let obj, key, fn, arrayMethod;
                if (["PropertyAccessExpression", "ElementAccessExpression"].includes(target.kind)) {
                    const loc = yield* access(target, env, self);
                    ({ obj, key } = loc);
                    arrayMethod = Array.isArray(obj) && !Object.hasOwn(obj, key) && arrayMethods.has(key);
                    if (!arrayMethod && !["promise", "builtin", "map", "set"].includes(meta.get(obj)?.kind)) fn = loc.get();
                } else fn = yield* ev(target);
                const values = [];
                for (const arg of children.slice(1)) values.push(yield* ev(arg));
                if (n.kind === "NewExpression") {
                    if (fn === MapClass || fn === SetClass) {
                        if (values.length) stop(n, "Expected an empty collection constructor");
                        return fn === MapClass ? allocate("map", n, { data: new Map() }) : allocate("set", n, { data: new Set() });
                    }
                    if (fn !== PromiseClass || !callable(values[0])) stop(n, "Unknown constructor");
                    const p = promise(n), [yes, no] = resolvers(p, n);
                    attempt(() => invoke(values[0], [native(yes), native(no)], undefined, n), no);
                    return p;
                }
                const m = meta.get(obj);
                if (arrayMethod) {
                    if (["at", "indexOf", "includes"].includes(key) && ref(values[key === "at" ? 0 : 1])) {
                        stop(n, "Effectful array index conversion");
                    }
                    if (obj.length > limit && !["push", "pop", "at"].includes(key)) stop(n, "Array operation budget exhausted");
                    const result = Reflect.apply(Array.prototype[key], obj, values);
                    if (["push", "pop", "shift", "unshift"].includes(key)) {
                        log("collection", n, { object: encode(obj), op: key, args: values.map(encode) });
                    }
                    return result;
                }
                if (m?.kind === "map" || m?.kind === "set") {
                    const methods = m.kind === "map" ? ["set", "get"] : ["add"];
                    if (![...methods, "has", "delete", "clear"].includes(key)) stop(n, "Unsupported collection method");
                    const v = m.data[key](...values);
                    if (!["has", "get"].includes(key)) log("collection", n, { object: encode(obj), op: key, args: values.map(encode) });
                    return v === m.data ? obj : v;
                }
                if (obj === ObjectClass && key === "is") return Object.is(values[0], values[1]);
                if (obj === PromiseClass && key === "resolve") return resolved(values[0], n);
                if (obj === PromiseClass && ["all", "race", "any", "allSettled"].includes(key)) {
                    return combine(key, values[0], n);
                }
                if (obj === PromiseClass && key === "reject") {
                    const p = promise(n);
                    settle(p, "rejected", values[0], n);
                    return p;
                }
                if (meta.get(obj)?.kind === "promise") {
                    if (key === "then") return chain(obj, values[0], values[1], n);
                    if (key === "catch") return chain(obj, undefined, values[0], n);
                }
                return invoke(fn, values, obj, n);
            }
            default: stop(n);
        }
    }
    for (const f of source.functions.values()) define(globals, f.id, closure(f.node, scope, undefined), false);
    declare(source.statements, scope, undefined);
    for (const s of source.statements) {
        if (!evaluate(s, scope, undefined).next().done) stop(s, "Top-level await");
    }
    const fn = globals.get(entry)?.value;
    if (entry !== "<module>" && !callable(fn)) stop(null, "Missing entry function " + entry);
    let result, threw = false;
    if (entry !== "<module>") {
        attempt(() => { result = invoke(fn, input, undefined, meta.get(fn).node); }, e => { result = e; threw = true; });
    }
    while (index < jobs.length) {
        const job = jobs[index];
        log("dispatch", job.node, { id: index++, job: job.kind });
        job.run();
    }
    const nodes = Object.create(null);
    for (const [obj, id] of ids) {
        const m = meta.get(obj);
        const fields = Object.fromEntries(Object.keys(obj).map(k => [k, encode(obj[k])]));
        nodes[id] = { kind: m.kind, line: m.line, fields };
        if (m.kind === "array") nodes[id].length = obj.length;
        if (m.kind === "map") nodes[id].entries = Array.from(m.data, ([k,v]) => [encode(k), encode(v)]);
        if (m.kind === "set") nodes[id].entries = Array.from(m.data, encode);
        if (m.getters?.size) nodes[id].getters = Object.fromEntries(Array.from(m.getters, ([k, v]) => [k, encode(v)]));
    }
    const bindings = Object.fromEntries(Array.from(globals, ([key, cell]) => [key, encode(cell.value)]));
    return { kind: "execution", entry, bindings, steps, inputs: input.map(encode), result: encode(result), threw,
        nodes, events, promises: promises.map(p => ({ id: ids.get(p), state: meta.get(p).state, value: encode(meta.get(p).value) })) };
}
