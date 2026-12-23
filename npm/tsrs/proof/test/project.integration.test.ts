import assert from "node:assert/strict";
import {
  existsSync,
  mkdirSync,
  mkdtempSync,
  readFileSync,
  renameSync,
  rmSync,
  writeFileSync,
} from "node:fs";
import { createRequire } from "node:module";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { expect, test } from "vite-plus/test";
import {
  analyzeProofWorkspace,
  checkProofs,
  proposeProofContracts,
} from "../src";

const policy = [
  "// @ensures result == requested",
  "// @total",
  "const allowed = (requested: boolean): boolean => { return requested; };",
  "export default allowed;",
].join("\n");
const caller =
  'import allowed from "./allowed"; export const live = allowed(true);';
const root = (run: (dir: string) => void) => {
  const dir = mkdtempSync(join(tmpdir(), "proof project "));
  try {
    writeFileSync(join(dir, "allowed.ts"), policy);
    writeFileSync(join(dir, "caller.ts"), caller);
    writeFileSync(
      join(dir, "allowed.test.ts"),
      'import check from "./allowed"; check(false);',
    );
    run(dir);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
};
const files = ["allowed.ts", "caller.ts", "allowed.test.ts"];
// Runtime replay starts a fresh Node process outside the test transform.
const load = createRequire(join(__dirname, "project.integration.test.ts"));
const compiled: typeof import("../src") = load("../dist/index.js");

test("checks local rules and replays real exports only on request in the compiled library", () => {
  root((rootDir) => {
    const options = {
      rootDir,
      files: [...files, "copy.ts", "on-load.cjs"],
      tsconfig: false,
      contractDirectory: "reviewed",
      limits: { batchSize: 1 },
    } as const;
    writeFileSync(join(rootDir, "package.json"), '{"type":"module"}');
    writeFileSync(
      join(rootDir, "allowed.ts"),
      'import "./on-load.cjs";\n' + policy,
    );
    writeFileSync(
      join(rootDir, "on-load.cjs"),
      'require("node:fs").writeFileSync("loaded", "yes");',
    );
    writeFileSync(
      join(rootDir, "copy.ts"),
      "const copy = (item: string) => item;",
    );
    mkdirSync(join(rootDir, "reviewed"));
    writeFileSync(
      join(rootDir, "reviewed/copy.json"),
      JSON.stringify({
        version: 1,
        modules: {
          "copy.ts": {
            "copy#1": [
              ["direct actions", 1, [{ actions: [0, 0, 0, 0] }]],
              ["bind item", 1, ["argument 0"]],
              ["return via return", 1, ["value item"]],
            ],
          },
        },
      }),
    );
    const result = compiled.checkProofs({ ...options, mode: "initialize" });
    expect(result.localProofs.programs).toBe(3);
    expect(result.inventory.functionsWithVerifiedContracts).toBe(2);
    expect(existsSync(join(rootDir, "loaded"))).toBe(false);
    for (const name of ["proof-api", "proof-wiring"]) {
      renameSync(
        join(rootDir, name + ".candidate.json"),
        join(rootDir, name + ".json"),
      );
    }
    compiled.checkProofs({ ...options, runtime: {} });
    expect(readFileSync(join(rootDir, "loaded"), "utf8")).toBe("yes");
    const report = join(rootDir, "coverage/policy-runtime.json");
    expect(JSON.parse(readFileSync(report, "utf8"))).toMatchObject({
      policies: 1,
      tested: 2,
      mismatches: 0,
    });
    writeFileSync(
      join(rootDir, "copy.ts"),
      "const copy = (item: string) => item.trim();",
    );
    expect(() => compiled.checkProofs({ ...options, runtime: {} })).toThrow(
      "TSRS rejected the local contracts",
    );
    expect(existsSync(report)).toBe(false);
    expect(existsSync(join(rootDir, "coverage/proofs.json"))).toBe(false);
    expect(
      readFileSync(join(rootDir, "coverage/proofs.failure.log"), "utf8"),
    ).toContain("copy#1");
  });
}, 30000);

test("replays shared and policy-specific samples separately across modules", () => {
  root((rootDir) => {
    const options = {
      rootDir,
      files: [...files, "other.ts"],
      tsconfig: false,
    } as const;
    writeFileSync(join(rootDir, "package.json"), '{"type":"module"}');
    const numeric = policy.replaceAll("boolean", "number");
    writeFileSync(join(rootDir, "allowed.ts"), numeric);
    writeFileSync(
      join(rootDir, "other.ts"),
      numeric.replaceAll("allowed", "other"),
    );
    const imports =
      'import allowed from "./allowed"; import other from "./other";';
    writeFileSync(
      join(rootDir, "caller.ts"),
      imports + " export const live = [allowed(1), other(1)];",
    );
    writeFileSync(
      join(rootDir, "allowed.test.ts"),
      imports + " allowed(0); other(0);",
    );
    compiled.checkProofs({ ...options, mode: "initialize", runtime: {} });
    const report = join(rootDir, "coverage/policy-runtime.candidate.json");
    const counts = () => {
      const { tests } = JSON.parse(readFileSync(report, "utf8")) as {
        tests: { name: string; tested: number }[];
      };
      return Object.fromEntries(
        tests.map(({ name, tested }) => [name, tested]),
      );
    };
    const original = counts();
    expect(original.allowed).toBeGreaterThan(0);
    expect(original.allowed).toBe(original.other);
    compiled.checkProofs({
      ...options,
      mode: "initialize",
      runtime: {
        samples: {
          common: { numbers: [120, 120] },
          policies: { allowed: { numbers: [121] } },
        },
      },
    });
    expect(counts()).toEqual({
      allowed: original.allowed + 2,
      other: original.other + 1,
    });
  });
}, 30000);

test("preserves reviewed files and rejects policy and caller drift in another directory", () => {
  root((rootDir) => {
    const options = { rootDir, files, tsconfig: false } as const;
    const read = (file: string) => readFileSync(join(rootDir, file), "utf8");
    expect(() => checkProofs(options)).toThrow("Missing approved");
    const initial = checkProofs({ ...options, mode: "initialize" });
    expect(initial.inventory.functionsWithVerifiedContracts).toBe(1);
    expect(initial.localProofs.programs).toBe(0);
    for (const name of ["proof-api", "proof-wiring"]) {
      expect(existsSync(join(rootDir, name + ".json"))).toBe(false);
      renameSync(
        join(rootDir, name + ".candidate.json"),
        join(rootDir, name + ".json"),
      );
    }
    const api = read("proof-api.json");
    expect(() => checkProofs({ ...options, mode: "initialize" })).toThrow(
      "without approved",
    );
    expect(checkProofs(options).quality.independent).toBe(1);
    const report = read("coverage/proofs.json");
    writeFileSync(
      join(rootDir, "allowed.ts"),
      policy.replace("return requested", "return !requested"),
    );
    expect(() => checkProofs({ ...options, mode: "candidate" })).toThrow(
      "allowed",
    );
    expect(read("coverage/proofs.json")).toBe(report);
    expect(read("proof-api.json")).toBe(api);
    expect(existsSync(join(rootDir, "proof-api.candidate.json"))).toBe(false);
    writeFileSync(join(rootDir, "allowed.ts"), policy);
    writeFileSync(join(rootDir, "caller.ts"), caller.replace("true", "false"));
    expect(() => checkProofs(options)).toThrow("Review changed");
    expect(existsSync(join(rootDir, "coverage/proofs.json"))).toBe(false);
    writeFileSync(join(rootDir, "caller.ts"), caller);
    mkdirSync(join(rootDir, "proofs/functions"), { recursive: true });
    writeFileSync(
      join(rootDir, "proofs/functions/old.json"),
      JSON.stringify({
        version: 1,
        modules: {
          "removed.ts": {
            "removed#1": [["direct actions", 1, [{ actions: [0, 0, 0, 0] }]]],
          },
        },
      }),
    );
    expect(() => checkProofs(options)).toThrow("Removed or renamed");
  });
}, 30000);

test("keeps analysis overrides and proposal pages outside the verification gate", () => {
  root((rootDir) => {
    const options = { rootDir, files, tsconfig: false } as const;
    const analysis = {
      ...options,
      overrides: new Map([
        ["caller.ts", "export const copy = (item: string) => item;"],
      ]),
    };
    const { flows } = analyzeProofWorkspace(analysis);
    expect(flows.map((flow) => flow.id)).toEqual(["copy#1"]);
    expect(analyzeProofWorkspace(options).flows).toHaveLength(0);
    expect(() => checkProofs(analysis)).toThrow("overrides");
    const result = proposeProofContracts(analysis);
    assert(result.sites > 0);
    expect(existsSync(join(result.folder, "project.json"))).toBe(true);
    expect(existsSync(join(rootDir, "proofs/functions"))).toBe(false);
    expect(() => checkProofs({ ...options, limits: { batchSize: 0 } })).toThrow(
      "Invalid proof limit",
    );
    expect(() =>
      analyzeProofWorkspace({ ...options, files: ["../outside.ts"] }),
    ).toThrow("outside");
    expect(() =>
      analyzeProofWorkspace({
        ...options,
        files: ["caller.ts", "./caller.ts"],
      }),
    ).toThrow("Duplicate");
  });
});
