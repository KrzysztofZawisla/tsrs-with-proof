#!/usr/bin/env node
// Explicit execution only. The imported TS module must be trusted, deterministic
// and isolated from external effects. Normal proof verification never imports it.
import fs from "node:fs";
import path from "node:path";
import { pathToFileURL } from "node:url";
import { args, main, requireValue, ROOT, run } from "./lib/cli.mjs";

const quote = JSON.stringify;
const operators = new Map(Object.entries({
    Add: "+",
    Sub: "-",
    Mul: "*",
    And: "&&",
    Or: "||",
    Iff: "===",
    Eq: "===",
    Ne: "!==",
    Le: "<=",
    Lt: "<",
    Ge: ">=",
    Gt: ">",
}));
function expression(node, params, written, post) {
    const emit = (v) => expression(v, params, written, post);
    if (node === "True" || node === "False") return node.toLowerCase();
    const [[kind, v]] = Object.entries(node);
    if (kind === "Var") {
        if (v === "result" && post) return "result";
        const old = v.match(/^old\((.*)\)$/);
        const index = params.indexOf(old?.[1] ?? v);
        requireValue(index >= 0 && (!post || old || !written.has(v)), "Cannot observe the final local binding " + v);
        return "input[" + index + "]";
    }
    if (kind === "Const" && Number.isSafeInteger(v)) return String(v);
    if (kind === "Decimal" && Number.isFinite(Number(v))) return String(Number(v));
    if (["Num", "Bool"].includes(kind)) return emit(v);
    if (kind === "Compare") return emit({ [v[0]]: v.slice(1) });
    if (kind === "Div") return "(" + emit(v.left) + " / " + emit(v.right) + ")";
    if (kind === "Implies") return "(!" + emit(v[0]) + " || " + emit(v[1]) + ")";
    if (kind === "Not" || kind === "Neg") return "(" + (kind === "Not" ? "!" : "-") + emit(v) + ")";
    if (kind === "Ite") return "(" + emit(v.cond) + " ? " + emit(v.then_value) + " : " + emit(v.else_value) + ")";
    if (kind === "Call" && ["Object.is", "Number.isFinite", "Number.isNaN"].includes(v.name)) {
        return v.name + "(" + v.args.map(emit).join(", ") + ")";
    }
    if (operators.has(kind)) return "(" + v.map(emit).join(" " + operators.get(kind) + " ") + ")";
    throw Error("Unsupported replay expression " + kind);
}
function literal(text) {
    if (["true", "false", "null", "undefined", "NaN", "-Infinity", "Infinity", "-0"].includes(text)) return text;
    if (text && Number.isFinite(Number(text))) return String(Number(text));
    const fraction = text?.match(/^\(\/ (\d+(?:\.\d+)?) (\d+(?:\.\d+)?)\)$/);
    if (fraction) return String(Number(fraction[1]) / Number(fraction[2]));
    throw Error("Unsupported model value " + text);
}
function scalar(f, model) {
    const names = f.params.map((p) => p.name);
    const written = new Set();
    function visit(n) {
        if (!n || typeof n !== "object") return;
        if (n.Assign) written.add(n.Assign.name);
        Object.values(n).forEach(visit);
    }
    visit(f.body);
    const inputs = f.params.map((p) => literal(model.get(p.name)));
    const checks = (clauses, post) => clauses.map((c) => expression(c, names, written, post)).join(" && ") || "true";
    return { inputs, setup: "", pre: checks(f.requires, false), post: checks(f.ensures, true) };
}
function scheduled(f, model) {
    const clauses = (kind) => f.clauses.filter((c) => c.startsWith(kind + " ")).map((c) => c.slice(kind.length + 1));
    const [queue] = clauses("Schedule");
    requireValue(queue && f.sources.length && !f.total, "Expected a finite scheduled race");
    const names = f.params.map((p) => p.name);
    const order = f.sources.map((s, i) => [Number(model.get("job[" + i + "].turn")), JSON.parse(s)]).sort((a, b) =>
        a[0] - b[0]
    );
    requireValue(order.every(([turn], i) => turn === i), "Incomplete schedule");
    const sources = order.map((pair) => pair[1]).filter((x) => x !== null);
    const objects = new Map();
    function ref(value) {
        if (!/^object#-?\d+$/.test(value)) return literal(value);
        if (!objects.has(value)) objects.set(value, "ref" + objects.size);
        return objects.get(value);
    }
    const inputs = names.map((name) =>
        name === queue ? "taskQueue({ order: " + quote(sources) + " })" : ref(model.get(name))
    );
    function operand(token) {
        if (token === "result") return "result";
        if (["true", "false", "null", "undefined"].includes(token)) return token;
        const [base, key] = token.split(".");
        const i = names.indexOf(base);
        requireValue(i >= 0 && base !== queue, "Unsupported reference " + token);
        return "input[" + i + "]" + (key ? "[" + quote(key) + "]" : "");
    }
    function checks(kind) {
        return clauses(kind).map((c) => {
            const match = c.match(/^([\w$]+(?:\.[\w$]+)?)\s*(===|!==)\s*([\w$]+(?:\.[\w$]+)?)$/);
            requireValue(match, "Expected a simple identity contract");
            return operand(match[1]) + " " + match[2] + " " + operand(match[3]);
        }).join(" && ") || "true";
    }
    const fields = [];
    for (const [label, value] of model) {
        const [base, key] = label.split(".");
        if (!key || !names.includes(base) || !objects.has(model.get(base)) || value === "<absent>") continue;
        if (
            !/^object#/.test(value) && !["undefined", "null", "false", "true"].includes(value) &&
            !Number.isFinite(Number(value))
        ) continue;
        fields.push(
            "Object.defineProperty(" + ref(model.get(base)) + ", " + quote(key) + ", { value: " + ref(value) +
                ", writable: true, enumerable: true, configurable: true });",
        );
    }
    const setup = [...Array.from(objects.values(), (name) => "const " + name + " = {};"), ...fields].join("\n");
    return { setup, inputs, pre: checks("Requires"), post: checks("Ensures"), queue: true };
}
main(async () => {
    const opt = args("Run a trusted TS module and generate a reproducing regression test.", {
        source: null,
        out: null,
        fn: null,
        format: "node",
        bin: path.join(ROOT, "target/debug/tsrs"),
    });
    requireValue(opt.source && opt.out && !fs.existsSync(opt.out), "Supply --source and a new --out file");
    const framework = new Map([["node", "node:test"], ["vitest", "vitest"], ["jest", "@jest/globals"]]).get(opt.format);
    requireValue(framework, "Unknown test format");
    const source = path.resolve(opt.source);
    const verdict = run([opt.bin, "--proof", "--proof-mode", "strict", "--proof-json", source], { check: false });
    requireValue(
        verdict.status === 1 && verdict.stdout.trim().startsWith("{"),
        verdict.stderr || "Expected a failing proof",
    );
    const data = JSON.parse(verdict.stdout);
    const candidates = data.report.functions.filter((f) => f.status === "Failed" && (!opt.fn || opt.fn === f.name));
    requireValue(candidates.length === 1, "Select one failed function with --fn");
    const entry = candidates[0], f = data.failed_contracts[entry.name];
    requireValue(f?.exported && !f.module_path, "Expected a directly exported function");
    const detail = entry.errors.find((s) => s.includes("SMT model: "));
    const pairs = detail?.split("SMT model: ")[1]?.slice(0, -1).split(", ") ?? [];
    const model = new Map(pairs.map((pair) => pair.split(" = ")));
    const spec = f.arithmetic === "Collections" ? scheduled(f, model) : scalar(f, model);
    requireValue(spec.post !== "true", "No supported postcondition");
    const dir = path.dirname(path.resolve(opt.out));
    const relative = (file) => {
        let name = path.relative(dir, file).replaceAll("\\", "/");
        if (path.isAbsolute(name)) return pathToFileURL(file).href;
        return name.startsWith(".") ? name : "./" + name;
    };
    const imports = (resolve) =>
        "import * as subject from " + quote(resolve(source)) + ";\n" +
        (spec.queue
            ? "import { taskQueue } from " + quote(resolve(path.join(ROOT, "tools/proof-queue.mjs"))) + ";\n"
            : "");
    const body = (inputs) =>
        spec.setup + "\nconst input = [" + inputs.join(", ") + "];\n" +
        "assert.ok(" + spec.pre + ", 'precondition');\nconst result = await subject[" +
        quote(f.default ? "default" : entry.name) + "](...input);\n";
    // A parse error, a throw, a timeout or an unsatisfied premise is never a witness.
    function reproduces(inputs) {
        const code = "import assert from 'node:assert/strict';\n" + imports((f) => pathToFileURL(f).href) +
            body(inputs) +
            "if (!(" + spec.post + ")) console.log('TSRS_REPRODUCED');";
        const child = run([process.execPath, "--input-type=module", "-e", code], { check: false, timeout: 10 });
        return child.status === 0 && child.stdout.trim().split(/\r?\n/).at(-1) === "TSRS_REPRODUCED";
    }
    const input = spec.inputs;
    requireValue(reproduces(input), "No concrete postcondition violation reproduced in Node");
    if (!spec.queue) {
        for (let i = 0; i < Math.min(12, input.length); i++) {
            const choices = f.params[i].ty === "Boolean"
                ? ["false"]
                : ["0", "1", "-1", "2", "-2", "9007199254740992", "-9007199254740992"];
            const original = input[i];
            for (const small of choices) {
                if (small === original) break;
                if (Math.abs(Number(small)) > Math.abs(Number(original))) continue;
                if (reproduces(input.with(i, small))) {
                    input[i] = small;
                    break;
                }
            }
        }
    }
    requireValue(reproduces(input), "Unstable counterexample");
    const code = body(input) + "assert.ok(" + spec.post + ", 'postcondition');";
    const test = "import { test } from " + quote(framework) + ";\nimport assert from 'node:assert/strict';\n" +
        imports(relative) +
        "\ntest(" + quote(entry.name + " satisfies its contract") + ", async () => {\n" +
        code.trim().split("\n").map((line) => "    " + line).join("\n") + "\n});\n";
    fs.writeFileSync(opt.out, test, { flag: "wx" });
    console.log("Reproduced in Node and wrote", opt.out);
});
