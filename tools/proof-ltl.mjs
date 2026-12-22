// Universal LTL on an explicit transition graph. Search the product with
// a tableau for the negated property. Terminal nodes repeat indefinitely.
const dual = { and: "or", or: "and", U: "R", R: "U", X: "X" };

function negate(formula) {
    const until = [];
    let serial = 0;
    function build(f, negative, depth) {
        if (depth > 256 || serial >= 4096) throw new RangeError("Formula too large");
        const id = serial++;
        if (typeof f === "boolean" || typeof f === "function") return { id, op: "atom", f, negative };
        if (!Array.isArray(f)) throw new TypeError("Expected LTL expression");
        const [op, a, b] = f;
        const unary = ["!", "F", "G", "X"].includes(op);
        if (typeof op !== "string" || f.length !== (unary ? 2 : 3)) throw new TypeError("Invalid LTL arity");
        const sub = (term, sign = negative) => build(term, sign, depth + 1);
        if (op === "!") return sub(a, !negative);
        if (op === "F") return sub(["U", true, a]);
        if (op === "G") return sub(["R", false, a]);
        if (op === "=>") return sub(["or", ["!", a], b]);
        if (!Object.hasOwn(dual, op)) throw new TypeError("Unknown LTL operator");
        const node = { id, op: negative ? dual[op] : op, a: sub(a) };
        if (!unary) node.b = sub(b);
        if (node.op === "U") until.push(id);
        return node;
    }
    return { root: build(formula, true, 0), until };
}

// Each branch records the next obligations and precisely which strong
// untils were deferred. Release is allowed to hold forever.
function* expand(state, obligations, budget) {
    const stack = [{ todo: obligations.slice(), next: new Map(), pending: new Set() }];
    branch: while (stack.length) {
        const { todo, next, pending } = stack.pop();
        while (todo.length) {
            if (--budget.left < 0) return;
            const node = todo.pop();
            const { op, a, b } = node;
            if (op === "atom") {
                const value = typeof node.f === "function" ? node.f(state) : node.f;
                if (typeof value !== "boolean") throw new TypeError("Expected Boolean proposition");
                if (value === node.negative) continue branch;
            } else if (op === "X") next.set(a.id, a);
            else if (op === "and") todo.push(a, b);
            else if (op === "or") {
                stack.push({ todo: [...todo, b], next: new Map(next), pending: new Set(pending) });
                todo.push(a);
            } else {
                // U = b or (a and X U), R = b and (a or X R).
                if (op === "R") todo.push(b);
                stack.push({ todo: [...todo, op === "U" ? b : a], next: new Map(next), pending: new Set(pending) });
                next.set(node.id, node);
                if (op === "U") {
                    pending.add(node.id);
                    todo.push(a);
                }
            }
        }
        yield { next: [...next.values()].sort((x,y) => x.id - y.id), pending };
    }
}

// Compute strongly connected components without using the JS call stack.
function components(nodes) {
    const done = [], seen = new Set();
    for (const root of nodes) {
        if (seen.has(root)) continue;
        seen.add(root);
        const stack = [{ node: root, i: 0 }];
        while (stack.length) {
            const frame = stack.at(-1);
            const edge = frame.node.out[frame.i++];
            if (!edge) {
                done.push(stack.pop().node);
            } else if (!seen.has(edge.to)) {
                seen.add(edge.to);
                stack.push({ node: edge.to, i: 0 });
            }
        }
    }
    for (const root of done.reverse()) {
        if (root.group) continue;
        root.group = root;
        const todo = [root];
        while (todo.length) {
            for (const parent of todo.pop().incoming) {
                if (parent.group) continue;
                parent.group = root;
                todo.push(parent);
            }
        }
    }
}

function lasso(from, edge) {
    const trace = [];
    for (let p = from; p.parent; p = p.parent.from) trace.push(p.parent.step);
    trace.reverse();
    const cycle = trace.length;
    trace.push(edge.step);
    const back = new Map([[edge.to, null]]), todo = [edge.to];
    for (const n of todo) {
        if (n === from) break;
        for (const e of n.out) {
            if (e.to.group !== from.group || back.has(e.to)) continue;
            todo.push(e.to);
            back.set(e.to, { from: n, step: e.step });
        }
    }
    const tail = [];
    for (let p = back.get(from); p; p = back.get(p.from)) tail.push(p.step);
    return { holds: false, trace: trace.concat(tail.reverse()), cycle };
}

export function checkLtl(graph, formula, { limit = 50000 } = {}) {
    if (!graph.complete) return { holds: null, reason: "state budget" };
    if (!Number.isSafeInteger(limit) || limit < 1) throw new RangeError("Invalid product budget");
    const { root, until } = negate(formula);
    const nodes = [], ids = new Map(), budget = { left: limit * 32 };
    function intern(state, obligations, cursor, parent) {
        const key = JSON.stringify([state, cursor, obligations.map(n => n.id)]);
        if (ids.has(key)) return ids.get(key);
        const node = { state, obligations, cursor, parent, out: [], incoming: [] };
        nodes.push(node);
        ids.set(key, node);
        return node;
    }
    intern(0, [root], 0, null);
    const exhausted = { holds: null, reason: "LTL product budget" };
    for (const from of nodes) {
        const edges = graph.edges[from.state];
        const steps = edges.length ? edges : [{ to: from.state, terminal: true }];
        for (const { next, pending } of expand(graph.states[from.state], from.obligations, budget)) {
            // Complete one round only after each until obligation has
            // been discharged or absent at least once.
            let cursor = from.cursor;
            if (!pending.has(until[cursor])) cursor++;
            const accepting = cursor >= until.length;
            for (const move of steps) {
                if (--budget.left < 0) return exhausted;
                const step = { from: from.state, ...move };
                const to = intern(move.to, next, accepting ? 0 : cursor, { from, step });
                if (nodes.length > limit) return exhausted;
                from.out.push({ to, accepting, step });
                to.incoming.push(from);
            }
        }
        if (budget.left < 0) return exhausted;
    }
    components(nodes);
    for (const from of nodes) {
        const edge = from.out.find(e => e.accepting && from.group === e.to.group);
        if (edge) return lasso(from, edge);
    }
    return { holds: true, productStates: nodes.length };
}
