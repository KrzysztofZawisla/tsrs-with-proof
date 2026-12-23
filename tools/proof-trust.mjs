// Compare two unfiltered tsrs --proof-json reports. Exit 1 for changes needing review.
import fs from "node:fs";

function read(file) {
    const report = JSON.parse(fs.readFileSync(file, "utf8").replace(/^\uFEFF/, ""));
    if (report.filter != null || !report.report?.mode || !Array.isArray(report.trusted_base?.functions)) {
        throw Error("Expected an unfiltered --proof-json report");
    }
    const functions = new Map();
    for (const entry of report.trusted_base.functions) {
        const key = JSON.stringify([entry.module_path, entry.function]);
        if (functions.has(key) || !entry.arithmetic || !entry.source_hash || !Array.isArray(entry.assumptions)) {
            throw Error("Ambiguous function or missing provenance in " + file);
        }
        functions.set(key, entry);
    }
    return { mode: report.report.mode, functions };
}

const [, , baseline, current] = process.argv;
if (!baseline || !current) throw Error("Usage: node tools/proof-trust.mjs before.json after.json|--runtime-only");
const before = read(baseline);
const after = current === "--runtime-only" ? { mode: "RuntimeOnly", functions: new Map() } : read(current);
const changes = [];
for (const key of new Set([...before.functions.keys(), ...after.functions.keys()])) {
    const a = before.functions.get(key);
    const b = after.functions.get(key);
    const remaining = [...(a?.assumptions ?? [])];
    const added = [];
    for (const assumption of b?.assumptions ?? []) {
        const i = remaining.indexOf(assumption);
        if (i < 0) added.push(assumption);
        else remaining.splice(i, 1);
    }
    if (!a || !b || a.status !== b.status || a.arithmetic !== b.arithmetic ||
        a.core_validated !== b.core_validated || added.length || remaining.length || a.source_hash !== b.source_hash) {
        const review = !b || b.status !== "Verified" || b.arithmetic !== (a?.arithmetic ?? "Kernel") ||
            (a?.core_validated && !b.core_validated) || added.some(item => item !== "core-to-bytecode translation validated");
        changes.push({ key: JSON.parse(key), before: a, after: b, added, removed: remaining, review: Boolean(review) });
    }
}
const review = before.mode !== after.mode || changes.some(c => c.review);
console.log(JSON.stringify({ before: before.mode, after: after.mode, review, changes }, null, 2));
if (review) process.exitCode = 1;
