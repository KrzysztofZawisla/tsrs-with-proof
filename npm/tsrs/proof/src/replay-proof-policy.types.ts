import type { RuntimeSamples } from "./options";
import type {
  FormulaContext,
  RuntimeScalar,
} from "./compile-proof-formula.types";
import type { ReplayPolicy } from "./proof-workspace.types";
type ReplayProofPolicyArguments = {
  policy: ReplayPolicy;
  extraSamples?: RuntimeSamples;
  contract: unknown;
  invoke: (input: RuntimeScalar | FormulaContext) => unknown;
};
type FailedComparison = {
  args: FormulaContext;
  result: RuntimeScalar;
  clause: number;
};
type ReplayResult = {
  name: string;
  path: string;
  tested: number;
  outsidePreconditions: number;
  mismatches: number;
  failures: FailedComparison[];
};
export type { ReplayProofPolicyArguments, ReplayResult };
