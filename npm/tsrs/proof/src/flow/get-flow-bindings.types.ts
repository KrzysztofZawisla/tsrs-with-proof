import type ts from "typescript";
import type { FlowFunction, Frame, Render } from "./flow.types";
type GetFlowBindingsArguments = {
  owner: FlowFunction;
  describeNode: Render;
  source: ts.SourceFile;
};
type Origin = string | { test: string; yes: Origin; no: Origin };
type Binding = {
  node: ts.ParameterDeclaration | ts.BindingElement;
  from: Origin;
  frame?: Frame;
};
export type { Binding, GetFlowBindingsArguments, Origin };
