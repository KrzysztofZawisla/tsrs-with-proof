import type ts from "typescript";
import type createFlowSelector from "./create-flow-selector";
import type { Render } from "./flow.types";
type GetFlowValueArguments = {
  expression: ts.Expression;
  describeNode: Render;
  selector?: ReturnType<typeof createFlowSelector>;
};
export type { GetFlowValueArguments };
