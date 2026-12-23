import type ts from "typescript";
import type { Render } from "./flow.types";
type GetFlowControlArguments = {
  node: ts.Node;
  describeNode: Render;
  point: (node: ts.Node) => string;
};
export type { GetFlowControlArguments };
