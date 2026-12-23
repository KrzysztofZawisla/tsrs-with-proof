import type ts from "typescript";
import type { Render } from "./flow.types";
type GetFlowQuantityArguments = {
  expression: ts.Expression;
  describeNode: Render;
};
export type { GetFlowQuantityArguments };
