import type ts from "typescript";
import type { FlowFunction, Render } from "./flow.types";
type GetFlowEffectArguments = {
  node: ts.Node;
  owner: FlowFunction;
  describeNode: Render;
  point: (node: ts.Node) => string;
};
export type { GetFlowEffectArguments };
