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
    const mode = index % 7;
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
    } else if (mode === 6) {
        const [first, second] = rng.shuffle(["resolve", "reject"]);
        source = `export async function ${name}(flag: boolean): Promise<number> {
  let trace = flag ? 1 : 0;
  Promise.resolve({
    then(resolve: any, reject: any) {
      trace = trace * 10 + 1;
      ${first}(0);
      ${second}(1);
      throw 2;
    }
  } as any).then(() => { trace = trace * 10 + 3; }, () => { trace = trace * 10 + 4; });
  await 0;
  trace = trace * 10 + 2;
  await 0;
  return trace;
}`;
    } else if (mode === 5) {
        const [first, second, third] = rng.shuffle([1, 2, 3]);
        source = `export async function ${name}(flag: boolean): Promise<number> {
  let trace = flag ? 1 : 0;
  Promise.reject(0).catch(() => { trace = trace * 10 + ${first}; })
    .then(() => { trace = trace * 10 + ${third}; });
  Promise.resolve(0).then(() => { trace = trace * 10 + ${second}; });
  await 0;
  await 0;
  return trace;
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


// External engines receive only generated, closed JS programs. All results are
// compared in a fixed order after awaiting each call independently.
function differential(options, probes, source, dir, label) {
    if (!options.engine.length) return;
    const script = path.join(dir, label + ".js");
    const calls = probes.map(p => p.name).join(",");
    write(script, '"use strict";\n' + source.replace(/\bexport\s+/g,"") +
        `\n(async () => {
    const values = [];
    for (const fn of [${calls}]) values.push([await fn(false),await fn(true)]);
    (typeof print === "function" ? print : console.log)(JSON.stringify(values));
})();\nif (typeof drainJobQueue === "function") drainJobQueue();\n`);
    for (const engine of options.engine) {
        const result = run([engine,script],{timeout:30});
        const data = JSON.parse(result.stdout.trim());
        requireValue(JSON.stringify(data) === JSON.stringify(probes.map(p=>p.expected)),
            "Runtime mismatch for " + label + " in " + engine + ". See " + script);
        console.log("Matched",label,"in",engine);
    }
}

async function structural(options, probes, dir) {
    const mutations = [
        ["alias", "keys.set(chosen,", "keys.set(a,"],
        ["operator", "acc + v", "acc - v"],
        ["branch", "flag ? a : b", "flag ? b : a"],
        ["presence", "flag ? { value:", "!flag ? { value:"],
        ["reaction", "x => x + 1", "x => x + 9"],
        ["microtask", /(  Promise\.reject\(0\)\.catch[^\n]+\n    \.then[^\n]+)\n(  Promise\.resolve\(0\)\.then[^\n]+)/, "$2\n$1"],
        ["settlement", /(resolve|reject)\(0\);\s+(resolve|reject)\(1\);/, "$2(1); $1(0);"],
    ];
    const variants = [];
    for (const p of probes) {
        for (const [kind,from,to] of mutations) {
            const changed = p.annotated.replace(from,to);
            if (changed === p.annotated) continue;
            const name = "variant"+variants.length;
            variants.push({kind,name,expected:p.expected,source:changed.replace("function "+p.name+"(","function "+name+"(")});
        }
    }
    const script=stripTypeScriptTypes(declarations+variants.map(m=>m.source).join("\n"));
    const mod=await import("data:text/javascript;base64,"+Buffer.from(script).toString("base64"));
    const changed=[];
    for(const m of variants){
        const actual=[await mod[m.name](false),await mod[m.name](true)];
        if(actual.some((v,i)=>!Object.is(v,m.expected[i]))) changed.push({...m,actual});
    }
    writeJSON(path.join(dir,"structural.json"),changed);
    for(let i=0;i<changed.length;i+=100){
        const batch=changed.slice(i,i+100);
        const file=path.join(dir,"structural-"+i+".ts");
        write(file,declarations+batch.map(m=>m.source).join("\n"));
        const verdict=run([options.bin,"--proof","--proof-mode","strict","--proof-json",file],{check:false});
        write(file+".json",verdict.stdout);
        const reports=JSON.parse(verdict.stdout).report.functions;
        for(const m of batch){
            const r=reports.find(f=>f.name===m.name);
            if(r?.status==="Failed" && r.obligations.some(o=>!o.proved && o.name.includes("ensures"))) continue;
            write(path.join(dir,"repro.ts"),declarations+m.source+"\n");
            throw Error("Unexpected "+r?.status+" for "+m.kind+" mutant "+m.name+" in "+dir);
        }
    }
    console.log("Rejected",changed.length,"behavior-changing mutants. Skipped",variants.length-changed.length,"equivalent on the input domain.");
}

main(async () => {
    const options = args("Fuzz proof lowering against the host JS engine.", {
        seed: 20261222, cases: 50, mutate: false, structural: false, engine: [], bin: path.join(ROOT, "target/debug/tsrs"),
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
    differential(options,probes,stripTypeScriptTypes(original),dir,"original");
    differential(options,probes,fs.readFileSync(output,"utf8"),dir,"instrumented");
    if (options.structural) await structural(options,probes,dir);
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
    if (options.mutate) {
        // Use a wrong but well-typed return. Check every verdict individually,
        // so an unrelated syntax error cannot count as a killed mutant.
        const mutants = probes.map(p => {
            const wrong = Math.max(...p.expected) + 1;
            const source = p.annotated.replace(/^(  return )[^\n]+;$/m, (_, prefix) => prefix + wrong + ";");
            requireValue(source !== p.annotated, "missing mutation site for " + p.name);
            return source;
        });
        const mutantInput = path.join(dir, "mutants.ts");
        write(mutantInput, declarations + mutants.join("\n"));
        const verdict = run([options.bin, "--proof", "--proof-mode", "strict", "--proof-json", mutantInput], { check: false });
        write(path.join(dir, "mutants.json"), verdict.stdout);
        const results = JSON.parse(verdict.stdout).report.functions;
        const missed = probes.filter(p => !results.some(f => f.name === p.name && f.status === "Failed" &&
            f.obligations.some(o => !o.proved && o.name.includes("ensures"))));
        requireValue(!missed.length, "Mutations without a rejected postcondition: " + missed.map(p => p.name).join(", ") + ". See " + dir);
        console.log(`Rejected ${probes.length} return mutations.`);
    }
    console.log(`Matched ${2 * probes.length} calls for seed ${options.seed}. Inputs and witnesses in ${dir}`);
});
