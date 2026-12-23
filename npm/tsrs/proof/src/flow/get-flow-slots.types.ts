import type ts from "typescript";
import type { Render } from "./flow.types";
type GetFlowSlotsArguments = {
  node: ts.Node;
  describeNode: Render;
  source: ts.SourceFile;
};
export type { GetFlowSlotsArguments };
