import type ts from "typescript";
import type { FlowFunction, Render, Selection } from "./flow.types";
type GetFlowOutcomeArguments = {
  owner: FlowFunction;
  source: ts.SourceFile;
  describeNode: Render;
};
type Scope = ReadonlyMap<string, Selection>;
type Continue = () => Selection | undefined;
type Block = {
  statements: readonly ts.Statement[];
  scope: Scope;
  next: Continue;
};
type Step = { statement: ts.Statement; scope: Scope; next: Continue };
export type { Block, Continue, GetFlowOutcomeArguments, Scope, Step };
