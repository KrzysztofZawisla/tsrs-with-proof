#!/usr/bin/env node
// Compare generated, closed TypeScript cases with both the proof verdict
// and the instrumented module. Never execute arbitrary input files.
import fs from "node:fs";
import path from "node:path";
import { stripTypeScriptTypes } from "node:module";
import { pathToFileURL } from "node:url";
import { ROOT, args, main, random, requireValue, run, write, writeJSON } from "../lib/cli.mjs";

function generate(rng, index) {
    const name = `probe${index}`;
    const n = rng.int(1, 25);
    const m = rng.int(1, 25);
    const items = Array.from({ length: rng.int(1, 8) }, () => rng.int(0, 15));
    const which = rng.choice(["a", "b", "chosen"]);
    const op = rng.choice(["+", "-", "*"]);
    const head = `export function ${name}(flag: boolean): number`;
    const mode = index % 5;
    let source;
    if (mode === 0) {
        source = `// @finite
${head} {
  const a = { x: ${n} };
  const b = { x: ${n} };
  const chosen = flag ? a : b;
  const keys = new Map([[a, 1], [b, 2]]);
  const distinct = new Set([a, b, chosen]);
  ${which}.x = ${m};
  keys.set(chosen, ${n});
  return a.x + b.x * 2 + keys.get(${which})! + distinct.size;
}`;
    } else if (mode === 1) {
        source = `// @finite
${head} {
  const a = [${items.join(", ")}];
  const b = a.map((v, i) => v ${op} i).filter(v => flag ? v < ${n} : v >= ${n});
  return b.reduce((acc, v) => acc + v, ${m});
}`;
    } else if (mode === 2) {
        source = `// @heap
${head} {
  const a: Link = { value: ${n}, next: null };
  const b: Link = { value: ${m}, next: a };
  const chosen = flag ? a : b;
  a.next = b;
  ${which}.next!.value = ${rng.int(1, 100)};
  return a.value + 2 * b.value + chosen.next!.value;
}`;
    } else if (mode === 3) {
        source = `// @finite
${head} {
  const cell: Cell = flag ? { value: ${n} } : {};
  const alias = cell;
  if (cell.value != null) alias.value = ${rng.choice(["null", "undefined", String(m)])};
  return cell.value === undefined ? 1 : cell.value === null ? 2 : cell.value;
}`;
    } else {
        const order = rng.shuffle(["a", "b", "c"]).join(", ");
        source = `export async function ${name}(flag: boolean): Promise<number> {
  const a = Promise.resolve(${n}).then(x => x + 1);
  const b = Promise.resolve(${m}).then(x => x + 2);
  const c = ${rng.choice(["a", "b"])}.then(x => x + 3);
  return await Promise.${rng.choice(["race", "any"])}([${order}]);
}`;
    }
    return { name, source };
}

const declarations = `interface Link { value: number; next: Link | null }
interface Cell { value?: number | null }
`;

main(async () => {
    const options = args("Fuzz proof lowering against the host JS engine.", {
        seed: 20261222, cases: 50, bin: path.join(ROOT, "target/debug/tsrs"),
    });
    requireValue(Number.isInteger(options.cases) && options.cases > 0 && options.cases <= 500, "expected 1..500 cases");
    const rng = random(options.seed);
    const probes = Array.from({ length: options.cases }, (_, i) => generate(rng, i));
    const original = declarations + probes.map(p => p.source).join("\n");
    const plain = await import("data:text/javascript;base64," + Buffer.from(stripTypeScriptTypes(original)).toString("base64"));
    for (const p of probes) {
        p.expected = [await plain[p.name](false), await plain[p.name](true)];
        const [no, yes] = p.expected;
        requireValue(p.expected.every(Number.isSafeInteger), "expected a safe integer witness");
        p.annotated = `// @ensures (flag => result == ${yes}) && (!flag => result == ${no})\n${p.source}`;
    }
    const root = path.join(ROOT, "target", "proof-fuzz");
    fs.mkdirSync(root, { recursive: true });
    const dir = fs.mkdtempSync(path.join(root, `${options.seed}-`));
    const input = path.join(dir, "cases.ts");
    const output = path.join(dir, "checked.mjs");
    write(input, declarations + probes.map(p => p.annotated).join("\n"));
    writeJSON(path.join(dir, "expected.json"), probes.map(({ name, expected }) => ({ name, expected })));
    const result = run([options.bin, "--proof", "--proof-mode", "strict", "--proof-emit-js", output, input], { check: false });
    if (result.status !== 0) {
        write(path.join(dir, "verification.log"), result.stdout + result.stderr);
        throw Error(`Verification failed for seed ${options.seed}. See ${dir}`);
    }
    const instrumented = await import(pathToFileURL(output));
    for (const p of probes) {
        for (const flag of [false, true]) {
            try {
                const actual = await instrumented[p.name](flag);
                requireValue(Object.is(actual, p.expected[Number(flag)]), `unexpected result ${actual}`);
            } catch (error) {
                write(path.join(dir, "repro.ts"), declarations + p.annotated + "\n");
                throw Error(`${p.name}(${flag}), seed ${options.seed}, ${error.message}. See ${dir}`);
            }
        }
    }
    console.log(`Matched ${2 * probes.length} calls for seed ${options.seed}. Inputs and witnesses in ${dir}`);
});
