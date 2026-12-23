import type ts from "typescript";
import type { FlowFunction } from "./flow.types";
type GetFlowDestinationArguments = {
  node: ts.Node;
  owner: FlowFunction;
  kind: "throw" | "return" | "break" | "continue";
  point: (node: ts.Node) => string;
};
export type { GetFlowDestinationArguments };
