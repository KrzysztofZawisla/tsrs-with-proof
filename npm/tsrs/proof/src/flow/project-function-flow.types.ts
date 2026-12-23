import type ts from "typescript";
import type { ProofUnit } from "../proof-workspace.types";
import type { FlowFunction, Render } from "./flow.types";
type ProjectFunctionFlowArguments = {
  owner: FlowFunction;
  describeNode: Render;
  source: ts.SourceFile;
  resolvePolicy?: (call: ts.CallExpression) => ProofUnit | undefined;
};
export type { ProjectFunctionFlowArguments };
