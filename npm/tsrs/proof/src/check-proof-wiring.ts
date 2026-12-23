import { join } from "node:path";
import type { WiringChecks } from "./options";
import { readFileSync, writeFileSync } from "node:fs";
import { isDeepStrictEqual } from "node:util";
import type { ProofInventory } from "./proof-workspace.types";

type Wiring = {
  version: 5;
  localContracts: Record<string, string>;
  contracts: Record<
    string,
    {
      source: string;
      tests: string[];
      callers: Record<string, { count: number; fingerprint: string }>;
    }
  >;
  modules: Record<
    string,
    {
      functions: number;
      decisions: number;
      guards?: string;
      imports?: string[];
    }
  >;
};
type CheckWiringArguments = {
  inventory: ProofInventory;
  localContracts: Record<string, string>;
  saveCandidate: boolean;
  rootDir?: string;
  checks?: WiringChecks;
};

const checkProofWiring = ({
  inventory,
  localContracts,
  saveCandidate,
  rootDir = process.cwd(),
  checks = {},
}: CheckWiringArguments): void => {
  const { units, modules } = inventory;
  const current: Wiring = {
    version: 5,
    localContracts,
    contracts: Object.create(null),
    modules: Object.create(null),
  };
  const runtime = modules.filter((module) => {
    return module.kind !== "test" && module.kind !== "declaration";
  });
  for (const unit of units) {
    const tests = modules
      .filter((item) => {
        return (
          item.kind === "test" &&
          /\.(?:test|spec)\.[cm]?[jt]sx?$/.test(item.path) &&
          item.calls[unit.name] > 0
        );
      })
      .map((item) => {
        return item.path;
      });
    if (checks.requireTestCalls !== false && !tests.length) {
      throw new Error(
        "Missing direct test call for " + unit.name + " in " + unit.path,
      );
    }
    const callers: Wiring["contracts"][string]["callers"] = Object.fromEntries(
      runtime
        .filter((module) => {
          return module.calls[unit.name] > 0;
        })
        .map((module) => {
          return [
            module.path,
            {
              count: module.calls[unit.name],
              fingerprint: module.callFingerprints[unit.name],
            },
          ];
        }),
    );
    if (checks.requireRuntimeCalls !== false && !Object.keys(callers).length) {
      throw new Error(
        `No runtime call to ${unit.name} in ${unit.path}. Test calls do not count.`,
      );
    }
    current.contracts[unit.name] = { source: unit.path, callers, tests };
  }
  for (const module of runtime) {
    const {
      path,
      functions,
      decisions,
      guardFingerprint,
      imports,
      discardedCalls,
    } = module;
    if (discardedCalls.length) {
      throw new Error(
        "Discarded proof result in " +
          path +
          " for " +
          discardedCalls.join(", "),
      );
    }
    current.modules[path] = {
      functions,
      decisions,
      ...(decisions ? { guards: guardFingerprint } : {}),
      ...(imports.length ? { imports } : {}),
    };
  }
  if (saveCandidate) {
    writeFileSync(
      join(rootDir, "proof-wiring.candidate.json"),
      JSON.stringify(current, null, 2) + "\n",
    );
    return;
  }
  const approved = JSON.parse(
    readFileSync(join(rootDir, "proof-wiring.json"), "utf8"),
  ) as Wiring;
  if (
    approved.version !== 5 ||
    !approved.contracts ||
    !approved.modules ||
    !approved.localContracts
  ) {
    throw new Error("Unsupported proof wiring baseline");
  }
  const changes: string[] = [];
  const compare = (
    section: "contracts" | "modules" | "localContracts",
  ): void => {
    const before = approved[section];
    const after = current[section];
    for (const key of new Set([
      ...Object.keys(before),
      ...Object.keys(after),
    ])) {
      if (!isDeepStrictEqual(before[key], after[key])) {
        changes.push(`${section}/${key}`);
      }
    }
  };
  compare("contracts");
  compare("localContracts");
  compare("modules");
  if (changes.length) {
    throw new Error(
      "Review changed local contracts, policy calls, tests, imports or control flow with --write-candidate\n" +
        changes.join("\n"),
    );
  }
};
export default checkProofWiring;
