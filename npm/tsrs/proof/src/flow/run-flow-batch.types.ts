import type { ProofLimits } from "../options";
import type { Obligation } from "./flow.types";
type RunFlowBatchArguments = {
  units: Obligation[];
  directory: string;
  limits?: ProofLimits;
  failurePath?: string;
};
export type { RunFlowBatchArguments };
