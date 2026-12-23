import type { ProofLimits } from "../options";
import type { FunctionFlow } from "./flow.types";
type VerifyFunctionFlowsArguments = {
  flows: FunctionFlow[];
  directory: string;
  limits?: ProofLimits;
  failurePath?: string;
  contractDirectory?: string;
  /** Only the full gate may skip an empty local phase after scalar verification. */
  scalarOnly?: boolean;
};
export type { VerifyFunctionFlowsArguments };
