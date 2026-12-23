// Exercise the reviewed local rules on the verifier itself. This is coverage
// of selected transfers in the implementation, not a proof of solver soundness.
import { mkdirSync, mkdtempSync, readdirSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { analyzeProofWorkspace, verifyFunctionFlows } from "./dist/index.js";

const rootDir = fileURLToPath(new URL(".", import.meta.url));
const files = readdirSync(join(rootDir, "src"), { recursive: true })
    .filter(file => file.endsWith(".ts"))
    .map(file => "src/" + file.replaceAll("\\", "/"));
files.push("test/flow/get-flow-fixture.ts");
const { inventory, flows } = analyzeProofWorkspace({ rootDir, files, tsconfig: false });
if (inventory.units.length) throw new Error("Run the scalar gate for annotated functions");
const coverage = join(rootDir, "coverage");
mkdirSync(coverage, { recursive: true });
const output = join(coverage, "proofs.json");
const failurePath = join(coverage, "proofs.failure.log");
rmSync(output, { force: true });
rmSync(failurePath, { force: true });
const directory = mkdtempSync(join(tmpdir(), "tsrs-workspace-"));
try {
    const evidence = verifyFunctionFlows({
        flows, directory, failurePath, contractDirectory: join(rootDir, "contracts"),
    });
    writeFileSync(output, JSON.stringify(evidence, null, 2) + "\n");
    console.log(`Verified ${evidence.rules} local rules in ${evidence.functions.length} functions (${evidence.goals} obligations).`);
} finally {
    rmSync(directory, { recursive: true, force: true });
}
