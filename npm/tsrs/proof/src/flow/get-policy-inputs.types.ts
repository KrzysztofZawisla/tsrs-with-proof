import type ts from "typescript";
import type { ProofUnit } from "../proof-workspace.types";
import type { Render } from "./flow.types";
type GetPolicyInputsArguments = {
  call: ts.CallExpression;
  policy: ProofUnit;
  describeNode: Render;
  source: ts.SourceFile;
};
export type { GetPolicyInputsArguments };
