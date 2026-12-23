import type ts from "typescript";
type CreateFlowRendererArguments = {
  source: ts.SourceFile;
  names: ReadonlyMap<ts.Node, string>;
};
export type { CreateFlowRendererArguments };
