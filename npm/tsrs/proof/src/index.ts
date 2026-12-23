// Importing the API must not scan the current project or execute its code.
export { default as analyzeProofWorkspace } from "./analyze-proof-workspace";
export { default as checkProofs } from "./check-proofs";
export { default as proposeProofContracts } from "./flow/propose-contracts";
export { default as loadFunctionContracts } from "./flow/load-function-contracts";
export { default as prepareFlowObligations } from "./flow/prepare-flow-obligations";
export { default as runFlowBatch } from "./flow/run-flow-batch";
export { default as verifyFunctionFlows } from "./flow/verify-function-flows";
export { default as getProofSamples } from "./get-proof-samples";
export { default as replayProofPolicy } from "./replay-proof-policy";
export type { Verification } from "./assert-proof-results.types";
export type {
  FlowEvidence,
  FunctionContracts,
  FunctionFlow,
  Obligation,
  Rule,
} from "./flow/flow.types";
export type {
  CheckProofsOptions,
  ProofLimits,
  ProofProject,
  ReplayOptions,
  RuntimeSamples,
  SampleValues,
  WiringChecks,
} from "./options";
export type {
  ProofKind,
  ProofInventory,
  ReplayPolicy,
} from "./proof-workspace.types";
export type ProofReport = ReturnType<typeof import("./check-proofs").default>;
