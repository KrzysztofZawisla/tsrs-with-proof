import type { ProofKind } from "./proof-workspace.types";

/** All project paths are relative to rootDir. The caller chooses the file set. */
export type ProofProject = {
  files: readonly string[];
  rootDir?: string;
  tsconfig?: string | false;
  classify?: (path: string) => {
    scope: string;
    kind: Exclude<ProofKind, "declaration">;
  };
  /** Optional in-memory edits for analysis. Never used for executable replay. */
  overrides?: ReadonlyMap<string, string>;
};

export type ProofLimits = {
  timeoutMs?: number;
  memoryMb?: number;
  processTimeoutMs?: number;
  batchSize?: number;
};

export type WiringChecks = {
  requireTestCalls?: boolean;
  requireRuntimeCalls?: boolean;
};

export type SampleValues = {
  numbers?: readonly number[];
  strings?: readonly string[];
};

export type RuntimeSamples = {
  common?: SampleValues;
  policies?: Readonly<Record<string, SampleValues>>;
};

export type ReplayOptions = {
  /** Optional Node preload resolved in the project, e.g. ts-node/register. */
  register?: string;
  samples?: RuntimeSamples;
};

export type CheckProofsOptions = Omit<ProofProject, "overrides"> & {
  contractDirectory?: string;
  checks?: WiringChecks;
  limits?: ProofLimits;
  runtime?: ReplayOptions;
  /** Initialization only writes proposals and fails if a baseline already exists. */
  mode?: "verify" | "candidate" | "initialize";
};
