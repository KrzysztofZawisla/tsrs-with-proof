import type ts from "typescript";
import type { FlowFunction, Render } from "./flow.types";
type GetFlowTracesArguments = {
  owner: FlowFunction;
  describeNode: Render;
  source: ts.SourceFile;
};
export type { GetFlowTracesArguments };
