import { spawnSync } from "node:child_process";
import {
  copyFileSync,
  existsSync,
  mkdirSync,
  mkdtempSync,
  rmSync,
  writeFileSync,
} from "node:fs";
import { createRequire } from "node:module";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import analyzeProofWorkspace from "./analyze-proof-workspace";
import assertProofResults from "./assert-proof-results";
import type { Verification } from "./assert-proof-results.types";
import checkProofWiring from "./check-proof-wiring";
import describeProofFailure from "./describe-proof-failure";
import verifyFunctionFlows from "./flow/verify-function-flows";
import type { CheckProofsOptions, ProofLimits, ReplayOptions } from "./options";
import type { ProofUnit } from "./proof-workspace.types";
import { resolveLimits, runSolver } from "./solver";
import writeProofReport from "./write-proof-report";

type ScalarRequest = {
  units: ProofUnit[];
  directory: string;
  failurePath: string;
  limits: ProofLimits;
  approvedApi?: string;
  snapshot?: string;
};

const verifyScalarPolicies = ({
  units,
  directory,
  failurePath,
  limits,
  approvedApi,
  snapshot,
}: ScalarRequest): Verification => {
  if (!units.length)
    throw new Error("No scalar contracts found in the repository");
  const input = join(directory, "policies.ts");
  writeFileSync(input, units.map(({ input }) => input).join("\n\n") + "\n");
  const run = runSolver({ directory, input, limits, approvedApi, snapshot });
  if (run.stderr) process.stderr.write(run.stderr);
  try {
    if (run.error) throw run.error;
    if (run.status !== 0)
      throw new Error(describeProofFailure({ output: run.stdout, units }));
    const result = JSON.parse(run.stdout) as Verification;
    assertProofResults({
      expected: units.map(({ name }) => name),
      guardedCalls: new Set(
        units.filter((unit) => unit.call).map(({ name }) => name),
      ),
      verification: result,
    });
    return result;
  } catch (error) {
    writeFileSync(failurePath, (run.stderr ?? "") + "\n" + (run.stdout ?? ""));
    throw error;
  }
};

type ReplayRequest = {
  units: ProofUnit[];
  rootDir: string;
  directory: string;
  options: ReplayOptions;
  runtimeReport: string;
  timeout: number;
};

const replayExports = ({
  units,
  rootDir,
  directory,
  options,
  runtimeReport,
  timeout,
}: ReplayRequest): void => {
  const local = createRequire(join(rootDir, "package.json"));
  const policies = units.map(({ replay }) => replay);
  writeFileSync(
    join(directory, "bindings.json"),
    JSON.stringify({ policies, extraSamples: options.samples }),
  );
  const replay = spawnSync(
    process.execPath,
    [
      "--max-old-space-size=320",
      ...(options.register ? ["-r", local.resolve(options.register)] : []),
      require.resolve("./replay-proofs"),
      directory,
    ],
    {
      cwd: rootDir,
      stdio: "inherit",
      timeout,
      killSignal: "SIGKILL",
      windowsHide: true,
    },
  );
  if (replay.error) throw replay.error;
  const output = join(directory, "runtime.json");
  if (!existsSync(output))
    throw new Error("Runtime contract comparison did not finish");
  copyFileSync(output, runtimeReport);
  if (replay.status !== 0) {
    throw new Error("Runtime contract comparison failed. See " + runtimeReport);
  }
};

/** Run the full gate on disk. A successful candidate never replaces a reviewed baseline. */
const checkProofs = (options: CheckProofsOptions) => {
  const {
    mode = "verify",
    runtime,
    checks,
    files,
    classify,
    tsconfig,
  } = options;
  if (mode !== "verify" && mode !== "candidate" && mode !== "initialize") {
    throw new Error("Unknown proof verification mode");
  }
  if ("overrides" in options)
    throw new Error("In-memory overrides are for analysis only");
  const rootDir = resolve(options.rootDir ?? process.cwd());
  const limits = resolveLimits(options.limits);
  const contractDirectory = resolve(
    rootDir,
    options.contractDirectory ?? "proofs/functions",
  );
  const coverage = join(rootDir, "coverage");
  const api = join(rootDir, "proof-api.json");
  const wiring = join(rootDir, "proof-wiring.json");
  const candidate = mode !== "verify";
  const suffix = candidate ? ".candidate.json" : ".json";
  const report = join(coverage, "proofs" + suffix);
  const runtimeReport = join(coverage, "policy-runtime" + suffix);
  const failurePath = join(coverage, "proofs.failure.log");
  const previews = [
    join(rootDir, "proof-api.candidate.json"),
    join(rootDir, "proof-wiring.candidate.json"),
  ];
  const clean = () => {
    rmSync(report, { force: true });
    if (candidate) {
      for (const path of previews) rmSync(path, { force: true });
    }
  };
  const directory = mkdtempSync(join(tmpdir(), "tsrs-proofs-"));
  try {
    mkdirSync(coverage, { recursive: true });
    clean();
    rmSync(failurePath, { force: true });
    if (runtime) rmSync(runtimeReport, { force: true });
    if (mode === "initialize" && (existsSync(api) || existsSync(wiring))) {
      throw new Error(
        "Initialization requires a project without approved baselines",
      );
    }
    if (mode !== "initialize" && !existsSync(api)) {
      throw new Error("Missing approved proof API " + api);
    }
    process.stdout.write("Resolving workspace sources and contracts...\n");
    const { inventory, flows } = analyzeProofWorkspace({
      rootDir,
      files,
      classify,
      tsconfig,
    });
    const { units, modules } = inventory;
    const snapshot = join(directory, "proof-api.json");
    process.stdout.write(
      `Found ${modules.length} modules. Checking ${units.length} scalar functions in strict mode with one solver job...\n`,
    );
    const verification = verifyScalarPolicies({
      units,
      directory,
      failurePath,
      limits,
      approvedApi: mode === "initialize" ? undefined : api,
      snapshot: candidate || runtime ? snapshot : undefined,
    });
    process.stdout.write(
      `Checking local contracts for ${flows.length} functions and callbacks...\n`,
    );
    const localProofs = verifyFunctionFlows({
      flows,
      directory,
      contractDirectory,
      failurePath,
      limits,
      scalarOnly: flows.length === 0,
    });
    process.stdout.write(
      "Checking call sites and repository control flow...\n",
    );
    checkProofWiring({
      rootDir,
      checks,
      inventory,
      saveCandidate: candidate,
      localContracts: localProofs.contractDigests,
    });
    if (runtime) {
      process.stdout.write(
        "Comparing the verified policies with their JavaScript exports...\n",
      );
      replayExports({
        units,
        rootDir,
        directory,
        options: runtime,
        runtimeReport,
        timeout: limits.processTimeoutMs,
      });
    }
    const result = writeProofReport({
      inventory,
      localProofs,
      verification,
      candidate,
      directory: coverage,
    });
    if (candidate) copyFileSync(snapshot, previews[0]);
    return result;
  } catch (error) {
    clean();
    throw error;
  } finally {
    rmSync(directory, { recursive: true, force: true });
  }
};

export default checkProofs;
