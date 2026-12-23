import { readFileSync, writeFileSync } from "node:fs";
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { createRequire } from "node:module";
import type { RuntimeSamples } from "./options";
import { join, resolve } from "node:path";
import type { ReplayPolicy } from "./proof-workspace.types";
import replayProofPolicy from "./replay-proof-policy";

// This child receives the typed bindings and the matching API snapshot directly
// from the verifier. It never uses an earlier coverage file to select modules.
const loadPolicy = createRequire(resolve("package.json"));
const directory = process.argv[2];
const input = readFileSync(join(directory, "proof-api.json"));
const api = JSON.parse(input.toString("utf8")) as {
  version: number;
  exports: Record<string, unknown>;
};
const { policies, extraSamples } = JSON.parse(
  readFileSync(join(directory, "bindings.json"), "utf8"),
) as { policies: ReplayPolicy[]; extraSamples?: RuntimeSamples };
const digest = (bytes: Buffer): string => {
  return createHash("sha256").update(bytes).digest("hex");
};
assert.equal(api.version, 2, "Unsupported proof API version");
assert(policies.length > 0, "No runtime policies selected");
const names = new Set(
  policies.map(({ name }) => {
    return name;
  }),
);
assert.equal(names.size, policies.length, "Duplicate runtime policy");
assert.deepEqual(
  names,
  new Set(Object.keys(api.exports)),
  "Runtime policies and solver API disagree",
);
for (const name of Object.keys(extraSamples?.policies ?? {})) {
  assert(names.has(name), "Unknown policy for runtime samples " + name);
}
let tested = 0;
let outsidePreconditions = 0;
let mismatches = 0;
let processed = 0;
const tests = policies.map((policy) => {
  const { name, path } = policy;
  const sourceHash = digest(readFileSync(path));
  const loaded: unknown = loadPolicy(resolve(path));
  assert(
    loaded &&
      typeof loaded === "object" &&
      "default" in loaded &&
      typeof loaded.default === "function" &&
      loaded.default.name === name,
    "Expected the verified default export " + name + " at " + path,
  );
  const target = loaded.default;
  const report = replayProofPolicy({
    policy,
    extraSamples,
    contract: api.exports[name],
    invoke: (args): unknown => {
      return target(args);
    },
  });
  tested += report.tested;
  outsidePreconditions += report.outsidePreconditions;
  mismatches += report.mismatches;
  if (report.mismatches) {
    process.stderr.write(
      path +
        " (" +
        name +
        ") violated a postcondition " +
        JSON.stringify(report.failures[0]) +
        "\n",
    );
  }
  processed++;
  if (processed % 32 === 0) {
    process.stdout.write(
      "Compared " + processed + " functions on " + tested + " runtime inputs\n",
    );
  }
  return { ...report, sourceHash };
});
const result = {
  source:
    "Finite calls to real policy exports. Boolean combinations, representative strings, integer boundaries and project samples. Integer formulas use BigInt.",
  apiHash: digest(input),
  policies: tests.length,
  tested,
  outsidePreconditions,
  mismatches,
  tests,
};
writeFileSync(
  join(directory, "runtime.json"),
  JSON.stringify(result, null, 2) + "\n",
);
process.stdout.write(
  "Checked " +
    tests.length +
    " policies on " +
    tested +
    " inputs. Excluded " +
    outsidePreconditions +
    " by precondition. Mismatches " +
    mismatches +
    ".\n",
);
if (mismatches !== 0) {
  process.exitCode = 1;
}
