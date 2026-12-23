#!/usr/bin/env node
// Independent proof-term checker. The supplied sequents are inputs.
// Use source-bound replay as well to verify their origin and completeness.
import { readFileSync, statSync } from "node:fs";
import { isDeepStrictEqual as same } from "node:util";
import assert from "node:assert/strict";

const file = process.argv[2];
assert(file && statSync(file).size <= 16 * 1024 * 1024, "Expected a certificate up to 16 MiB");
const bundle = JSON.parse(readFileSync(file, "utf8"), (_, v, ctx) => typeof v === "number" ? BigInt(ctx.source) : v);
function tag(v) {
    assert(v && typeof v === "object" && !Array.isArray(v) && Object.keys(v).length === 1);
    return Object.entries(v)[0];
}
function rat(q) {
    assert(typeof q.num === "bigint" && typeof q.den === "bigint" && q.den > 0n);
}
function linear(a) {
    rat(a.constant);
    assert(a.coeffs && typeof a.coeffs === "object" && !Array.isArray(a.coeffs));
    Object.values(a.coeffs).forEach(rat);
}
function formula(f) {
    if (f === "True" || f === "False") return;
    const [k, v] = tag(f);
    if (k === "Not") return formula(v);
    if (k === "Atom") {
        const [op, args] = tag(v);
        if (op === "BoolVar") return assert(typeof args === "string");
        assert(["Le", "Lt", "Eq"].includes(op) && Array.isArray(args) && args.length === 2);
        return args.forEach(linear);
    }
    assert(["And", "Or", "Implies"].includes(k) && Array.isArray(v) && v.length === 2);
    v.forEach(formula);
}
function omega(ctx, { goal, cert }) {
    formula(goal);
    const rows = [];
    function add(f, neg = false) {
        if (f.And && !neg) {
            f.And.forEach((x) => add(x));
            return;
        }
        if (f.Not && !neg) {
            add(f.Not, true);
            return;
        }
        const a = f.Atom;
        if (!a) return;
        if (a.Eq && !neg) {
            rows.push([...a.Eq, false], [a.Eq[1], a.Eq[0], false]);
        }
        if (a.Le || a.Lt) {
            const [x, y] = a.Le ?? a.Lt;
            rows.push(neg ? [y, x, !!a.Le] : [x, y, !!a.Lt]);
        }
    }
    ctx.forEach((f) => add(f));
    assert(goal === "False" || goal.Atom?.Le || goal.Atom?.Lt);
    add(goal, true);
    const sum = new Map();
    let strict = false;
    function accumulate(key, q, w, sign) {
        const [n, d] = sum.get(key) ?? [0n, 1n];
        const den = q.den * w.den;
        const num = n * den + sign * d * q.num * w.num;
        let a = num < 0n ? -num : num, b = den * d;
        while (b) [a, b] = [b, a % b];
        sum.set(key, [num / a, den * d / a]);
    }
    for (const [i, w] of cert) {
        rat(w);
        assert(w.num >= 0n && typeof i === "bigint" && i >= 0n && i < rows.length);
        const [l, r, s] = rows[i];
        if (!w.num) continue;
        strict ||= s;
        for (const [term, sign] of [[l, 1n], [r, -1n]]) {
            accumulate(null, term.constant, w, sign);
            for (const [x, v] of Object.entries(term.coeffs)) accumulate(x, v, w, sign);
        }
    }
    for (const [key, [n]] of sum) if (key !== null) assert.equal(n, 0n);
    const constant = sum.get(null)?.[0] ?? 0n;
    assert(constant > 0n || (constant === 0n && strict), "No arithmetic contradiction");
    return goal;
}
function check(ctx, proof) {
    if (proof === "TrueIntro") return "True";
    const [op, p] = tag(proof);
    const sub = (q) => check(ctx, q);
    const under = (f, q) => {
        formula(f);
        return check([...ctx, f], q);
    };
    const eq = (a, b) => ({ Atom: { Eq: [a, b] } });
    switch (op) {
        case "Assume":
            assert(ctx.some((f) => same(f, p)));
            return p;
        case "Omega":
            return omega(ctx, p);
        case "Refl":
            linear(p);
            return eq(p, p);
        case "Sym": {
            const [x, y] = sub(p).Atom.Eq;
            return eq(y, x);
        }
        case "EqFromLe":
        case "Trans": {
            const k = op === "Trans" ? "Eq" : "Le";
            const [a, b] = sub(p[0]).Atom[k], [c, d] = sub(p[1]).Atom[k];
            assert.deepEqual(b, c);
            if (k === "Le") assert.deepEqual(a, d);
            return eq(a, k === "Le" ? b : d);
        }
        case "AndIntro":
            return { And: [sub(p[0]), sub(p[1])] };
        case "AndElimL":
            return sub(p).And[0];
        case "AndElimR":
            return sub(p).And[1];
        case "OrIntroL":
            formula(p[1]);
            return { Or: [sub(p[0]), p[1]] };
        case "OrIntroR":
            formula(p[0]);
            return { Or: [p[0], sub(p[1])] };
        case "ImpliesIntro":
            return { Implies: [p[0], under(...p)] };
        case "ImpliesElim": {
            const [a, b] = sub(p[0]).Implies;
            assert.deepEqual(a, sub(p[1]));
            return b;
        }
        case "NotIntro":
            assert.equal(under(...p), "False");
            return { Not: p[0] };
        case "NotElim":
            assert.deepEqual(sub(p[0]).Not, sub(p[1]));
            return "False";
        case "FalseElim":
            assert.equal(sub(p[0]), "False");
            formula(p[1]);
            return p[1];
        case "Cut":
            assert.deepEqual(p.formula, sub(p.proof_of_formula));
            return under(p.formula, p.proof_of_goal);
        case "Cases":
        case "OrElim": {
            const c = p.cond;
            const cases = op === "Cases";
            const [a, b] = cases
                ? [c, c === "True" ? "False" : c === "False" ? "True" : c.Not ?? { Not: c }]
                : sub(p[0]).Or;
            const [x, l] = sub(cases ? p.when_true : p[1]).Implies;
            const [y, r] = sub(cases ? p.when_false : p[2]).Implies;
            assert.deepEqual(x, a);
            assert.deepEqual(y, b);
            assert.deepEqual(l, r);
            return l;
        }
        default:
            throw Error("Unknown proof constructor " + op);
    }
}
assert(Array.isArray(bundle.functions) && bundle.functions.length);
const names = new Set(bundle.functions.map((f) => f.function));
assert.equal(names.size, bundle.functions.length);
let count = 0;
for (const f of bundle.functions) {
    assert(f.function_ir.name === f.function && f.function_ir.arithmetic === "Kernel");
    for (const dep of [...f.dependency_names, ...f.recursive_dependencies]) assert(names.has(dep));
    for (const o of f.obligations) {
        o.context.forEach(formula);
        formula(o.goal);
        assert.deepEqual(check(o.context, o.proof), o.goal);
        count++;
    }
}
assert(count, "No proof terms");
console.log("Checked %d supplied obligations independently. Source binding requires CLI replay.", count);
