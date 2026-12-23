import { mkdirSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import analyzeProofWorkspace from "../analyze-proof-workspace";
import type { ProofProject } from "../options";
import describeFlowContract from "./describe-flow-contract";
import type { FunctionContracts, Rule } from "./flow.types";

// This command is separate from the verifier. Proposals may describe bugs
// in the candidate. A reviewer selects obligations against requirements.
const proposeProofContracts = (project: ProofProject) => {
  const { inventory, flows } = analyzeProofWorkspace(project);
  const groups = new Map(
    inventory.modules.map(({ path, kind, scope }) => {
      return [path, kind === "production" ? scope : kind];
    }),
  );
  const pages = new Map<string, FunctionContracts>();
  let sites = 0;
  for (const owner of flows) {
    const { path, id } = owner;
    const scope = groups.get(path);
    if (!scope || !/^[a-zA-Z0-9][a-zA-Z0-9_.-]*$/.test(scope)) {
      throw new Error("Unknown function scope for " + path);
    }
    const modules: FunctionContracts = pages.get(scope) ?? Object.create(null);
    const rules: Rule[] = [];
    const counts = new Map<string, number>();
    for (const site of owner.sites) {
      const [kind, ...cases] = describeFlowContract({ site });
      const ordinal = (counts.get(kind) ?? 0) + 1;
      counts.set(kind, ordinal);
      rules.push([kind, ordinal, ...cases]);
      sites++;
    }
    const group = modules[path] ?? Object.create(null);
    group[id] = rules;
    modules[path] = group;
    pages.set(scope, modules);
  }
  const folder = join(
    project.rootDir ?? process.cwd(),
    "coverage",
    "function-proposals",
  );
  mkdirSync(folder, { recursive: true });
  for (const [scope, modules] of pages) {
    writeFileSync(
      join(folder, scope + ".json"),
      JSON.stringify({ version: 1, modules }, null, 2) + "\n",
    );
  }
  process.stdout.write(
    "Proposed " +
      sites +
      " local rules for " +
      flows.length +
      " functions in " +
      folder +
      ". No verification was performed.\n",
  );
  return { sites, functions: flows.length, folder };
};

export default proposeProofContracts;
