import { spawnSync } from "node:child_process";
import { join } from "node:path";
import type { ProofLimits } from "./options";

type VerificationRequest = {
  directory: string;
  input: string;
  limits?: ProofLimits;
  approvedApi?: string;
  snapshot?: string;
};

const resolveLimits = (limits: ProofLimits = {}): Required<ProofLimits> => {
  const values = {
    timeoutMs: limits.timeoutMs ?? 8000,
    memoryMb: limits.memoryMb ?? 384,
    processTimeoutMs: limits.processTimeoutMs ?? 120000,
    batchSize: limits.batchSize ?? 300,
  };
  for (const [key, value] of Object.entries(values)) {
    if (!Number.isSafeInteger(value) || value <= 0 || value > 2147483647) {
      throw new Error("Invalid proof limit " + key);
    }
  }
  return values;
};

// The CLI shipped alongside this module must handle both kinds of proof.
// Do not use PATH, the project's other compilers or a shell to select it.
const runSolver = ({
  directory,
  input,
  limits,
  approvedApi,
  snapshot,
}: VerificationRequest) => {
  const { timeoutMs, memoryMb, processTimeoutMs } = resolveLimits(limits);
  return spawnSync(
    process.execPath,
    [
      join(__dirname, "..", "..", "bin", "tsrs"),
      "--proof",
      "--proof-mode",
      "strict",
      "--proof-quality",
      "--proof-json",
      "--proof-project-root",
      directory,
      ...(approvedApi ? ["--proof-api-check", approvedApi] : []),
      ...(snapshot ? ["--proof-api-save", snapshot] : []),
      "--proof-public",
      "--proof-no-assumptions",
      "--proof-no-trusted",
      "--proof-reject-vacuous",
      "--proof-strict-coverage",
      "--proof-min-coverage",
      "100",
      "--proof-jobs",
      "1",
      "--proof-timeout-ms",
      String(timeoutMs),
      "--proof-memory-mb",
      String(memoryMb),
      input,
    ],
    {
      stdio: ["ignore", "pipe", "pipe"],
      encoding: "utf8",
      maxBuffer: 24 * 1024 * 1024,
      timeout: processTimeoutMs,
      killSignal: "SIGKILL",
      windowsHide: true,
    },
  );
};

export { resolveLimits, runSolver };
