import { join } from "node:path";
import { mkdirSync, writeFileSync } from "node:fs";
import type { Verification } from "./assert-proof-results.types";
import type { FlowEvidence } from "./flow/flow.types";
import getProofReachability from "./get-proof-reachability";
import type { ProofInventory } from "./proof-workspace.types";
type ReportArguments = {
  inventory: ProofInventory;
  verification: Verification;
  localProofs: FlowEvidence;
  candidate: boolean;
  directory: string;
};
type Group = {
  files: number;
  functions: number;
  decisions: number;
  contracts: number;
  localContracts: number;
  callers: number;
  dependencies: number;
};
const writeProofReport = ({
  inventory,
  verification,
  localProofs,
  candidate,
  directory,
}: ReportArguments) => {
  const { units, modules } = inventory;
  const { coverage, quality, report } = verification;
  const counts = new Map<string, number>();
  for (const { path } of localProofs.functions) {
    counts.set(path, (counts.get(path) ?? 0) + 1);
  }
  const groups: Record<string, Group> = Object.create(null);
  const distances = getProofReachability(modules);
  const detail = modules.map((module) => {
    const key = module.kind === "production" ? module.scope : module.kind;
    const group = (groups[key] ??= {
      files: 0,
      functions: 0,
      decisions: 0,
      contracts: 0,
      localContracts: 0,
      callers: 0,
      dependencies: 0,
    });
    group.files++;
    group.functions += module.functions;
    group.decisions += module.decisions;
    group.contracts += module.contracts.length;
    group.localContracts += counts.get(module.path) ?? 0;
    const distance = distances.get(module.path);
    if (Object.keys(module.calls).length) {
      group.callers++;
    }
    if (distance !== undefined && distance > 1) {
      group.dependencies++;
    }
    return { ...module, distance };
  });
  const locations = units.map(({ name, path, line, input, call }) => {
    const references = modules.filter((module) => {
      return module.calls[name] > 0;
    });
    const runtimeCallers = references
      .filter((module) => {
        return module.kind !== "test" && module.kind !== "declaration";
      })
      .map((module) => {
        return { path: module.path, calls: module.calls[name] };
      });
    const testFiles = references
      .filter((module) => {
        return (
          module.kind === "test" &&
          /\.(?:test|spec)\.[cm]?[jt]sx?$/.test(module.path)
        );
      })
      .map((module) => {
        return module.path;
      });
    const contract = input.split("\n").filter((clause) => {
      return clause.startsWith("// @");
    });
    const conditions = contract
      .filter((clause) => {
        return clause.startsWith("// @requires ");
      })
      .map((clause) => {
        return clause.slice("// @requires ".length);
      });
    const guarantees = contract
      .filter((clause) => {
        return clause.startsWith("// @ensures ");
      })
      .map((clause) => {
        return clause.slice("// @ensures ".length);
      });
    const obligations = report.functions.find((item) => {
      return item.name === name;
    })?.obligations.length;
    return {
      name,
      path,
      line,
      conditions,
      verifiedCall: call ? { target: call.name, line: call.line } : undefined,
      guarantees,
      obligations,
      runtimeCallers,
      testFiles,
    };
  });
  mkdirSync(directory, { recursive: true });
  const runtime = detail.filter(({ kind }) => {
    return kind !== "test" && kind !== "declaration";
  });
  const scannedFunctions = runtime.reduce(
    (sum, item) => sum + item.functions,
    0,
  );
  const declared = locations.filter(({ conditions }) => {
    return conditions.length > 0;
  }).length;
  const covered = units.length + localProofs.functions.length;
  if (covered !== scannedFunctions) {
    throw new Error("Unaccounted functions in the proof report");
  }
  const result = {
    candidate,
    localProofs,
    inventory: {
      sourceFiles: detail.length,
      runtimeFiles: runtime.length,
      functions: scannedFunctions,
      // Preserve the original scalar-only metrics for existing consumers.
      provedFunctions: units.length,
      functionsWithLocalProofs: localProofs.functions.length,
      functionsWithVerifiedContracts: covered,
      functionsWithoutVerifiedContracts: scannedFunctions - covered,
      unprovedFunctions: scannedFunctions - units.length,
      directCallerFiles: runtime.filter((item) => {
        return Object.keys(item.calls).length > 0;
      }).length,
      controlFlowFiles: runtime.filter((item) => {
        return item.decisions > 0;
      }).length,
      verifiedPreconditionCalls: locations.filter(({ verifiedCall }) => {
        return Boolean(verifiedCall);
      }).length,
      functionsWithPreconditions: declared,
      functionsWithoutPreconditions: units.length - declared,
    },
    boundary: {
      proved:
        "Scalar policy bodies and preconditions for direct calls projected from verified policies",
      local:
        "Selected outcome, sequencing and value-flow contracts at reached program points. External observations are symbolic. A local contract does not certify the whole function.",
      structural:
        "Control flow, direct call sites, guarded binding references, test references and import distances",
      policiesWithPreconditions: declared,
      directCallPreconditionsProved: true,
      callerPreconditionsProved: false,
      excluded:
        "External implementations, indirect callers, the JS engine, unchecked paths, loop termination and scheduling",
    },
    coverage,
    quality,
    groups,
    locations,
    modules: detail,
  };
  const output = JSON.stringify(result, null, 2) + "\n";
  if (candidate) {
    writeFileSync(join(directory, "proofs.candidate.json"), output);
  } else {
    writeFileSync(join(directory, "proofs.json"), output);
  }
  process.stdout.write(
    `Verified ${quality.independent} contracts, ${coverage.proved}/${coverage.obligations} obligations, no assumptions or trusted declarations.\n`,
  );
  process.stdout.write(
    `The scan found ${scannedFunctions} non-test functions. ${units.length} have scalar proofs, ${declared} with caller preconditions.\n` +
      localProofs.functions.length +
      " functions have local proofs (" +
      localProofs.programs +
      " programs, " +
      localProofs.goals +
      " obligations). " +
      result.inventory.functionsWithoutVerifiedContracts +
      " functions have no contract.\n" +
      result.inventory.verifiedPreconditionCalls +
      " projected calls have proved preconditions. Other caller and dependency edges are structural evidence.\n" +
      "Group | files | functions | decisions | scalar proofs | local contracts | direct caller files | indirect importer files\n",
  );
  for (const [name, group] of Object.entries(groups)) {
    process.stdout.write(
      [
        name,
        group.files,
        group.functions,
        group.decisions,
        group.contracts,
        group.localContracts,
        group.callers,
        group.dependencies,
      ].join(" | ") + "\n",
    );
  }
  return result;
};
export default writeProofReport;
export type { Verification };
