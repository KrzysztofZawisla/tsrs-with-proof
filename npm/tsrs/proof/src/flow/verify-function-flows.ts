import { resolveLimits } from "../solver";
import { existsSync, mkdirSync } from "node:fs";
import { createHash } from "node:crypto";
import { join } from "node:path";
import type { FlowEvidence, FunctionProfile, Obligation } from "./flow.types";
import loadFunctionContracts from "./load-function-contracts";
import prepareFlowObligations from "./prepare-flow-obligations";
import runFlowBatch from "./run-flow-batch";
import type { VerifyFunctionFlowsArguments } from "./verify-function-flows.types";

const verifyFunctionFlows = ({
  flows,
  directory,
  limits,
  failurePath,
  contractDirectory = "proofs/functions",
  scalarOnly = false,
}: VerifyFunctionFlowsArguments): FlowEvidence => {
  // Even a scalar-only project must reject orphaned local specifications.
  const empty = scalarOnly && flows.length === 0;
  const contracts =
    empty && !existsSync(contractDirectory)
      ? {}
      : loadFunctionContracts({ directory: contractDirectory });
  const programs =
    empty && Object.keys(contracts).length === 0
      ? []
      : prepareFlowObligations({ flows, contracts });
  const functions: FunctionProfile[] = flows.map(
    ({ path, id, depth, line, column, sites }) => {
      return {
        path,
        id,
        depth,
        line,
        column,
        available: sites.length,
        proofs: [],
        proved: 0,
        goals: 0,
      };
    },
  );
  const profiles = new Map(
    functions.map((profile) => {
      return [profile.path + "\0" + profile.id, profile];
    }),
  );
  const evidence: FlowEvidence = {
    functions,
    programs: 0,
    rules: 0,
    contractDigests: Object.create(null),
    quality: { independent: 0, conditional: 0, assumptions: 0, trusted: 0 },
    goals: 0,
    branches: 0,
    effects: 0,
    values: 0,
    quantities: 0,
    actionBudgets: 0,
    bindings: 0,
    completions: 0,
    policyCalls: 0,
    policyInputs: 0,
  };
  // Protect the independent specification against silent deletion. These
  // digests are for the wiring comparison only, never input to a proof.
  for (const [path, group] of Object.entries(contracts)) {
    evidence.contractDigests[path] = createHash("sha256")
      .update(JSON.stringify(group))
      .digest("hex");
  }
  const root = join(directory, "flows");
  mkdirSync(root);
  const count = ({ kind, policy }: Obligation): void => {
    if (kind === "direct actions" || kind === "loop actions") {
      evidence.actionBudgets++;
    } else if (kind.startsWith("completion ")) {
      evidence.completions++;
    } else if (policy) {
      evidence.policyInputs++;
      if (policy.index === 0) {
        evidence.policyCalls++;
      }
    } else if (kind.startsWith("bind ")) {
      evidence.bindings++;
    } else if (kind.startsWith("select ")) {
      evidence.branches++;
    } else if (kind.startsWith("effect ")) {
      evidence.effects++;
    } else if (
      [
        "template length",
        "safe integer result",
        "branch visits",
        "sequence",
      ].includes(kind)
    ) {
      evidence.quantities++;
    } else {
      evidence.values++;
    }
  };
  const limit = resolveLimits(limits).batchSize;
  for (let offset = 0; offset < programs.length; offset += limit) {
    const units = programs.slice(offset, offset + limit);
    const result = runFlowBatch({
      units,
      directory: root,
      limits,
      failurePath,
    });
    const { quality } = evidence;
    quality.independent += result.quality.independent;
    quality.conditional += result.quality.conditional;
    quality.assumptions += result.quality.assumptions;
    quality.trusted += result.quality.trusted;
    const counts = new Map(
      result.report.functions.map((entry) => {
        return [entry.name, entry.obligations.length];
      }),
    );
    for (const unit of units) {
      const owner = profiles.get(unit.path + "\0" + unit.id);
      const goals = counts.get(unit.name);
      if (!owner || !goals) {
        throw new Error("Missing local verification evidence for " + unit.name);
      }
      const { name, line, kind, ordinal, input, ports, tests, fixed } = unit;
      const previous = owner.proofs.at(-1);
      if (previous?.kind !== kind || previous.ordinal !== ordinal) {
        owner.proved++;
        evidence.rules++;
        count(unit);
      }
      owner.proofs.push({
        policy: unit.policy,
        name,
        fixed,
        line,
        kind,
        ordinal,
        input,
        ports,
        tests,
        goals,
      });
      owner.goals += goals;
      evidence.goals += goals;
      evidence.programs++;
    }
    process.stdout.write(
      "Local contracts checked " +
        evidence.programs +
        "/" +
        programs.length +
        " (" +
        evidence.goals +
        " obligations)\n",
    );
  }
  if (
    profiles.size !== flows.length ||
    functions.some((profile) => {
      return (
        !profile.proved ||
        !profile.goals ||
        profile.proofs.length < profile.proved
      );
    }) ||
    programs.length !== evidence.programs
  ) {
    throw new Error("Incomplete local function verification");
  }
  return evidence;
};
export default verifyFunctionFlows;
