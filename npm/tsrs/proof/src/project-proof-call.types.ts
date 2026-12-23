import type ts from "typescript";
import type { ProofCall } from "./proof-workspace.types";
type ProjectProofCallArguments = {
  arrow: ts.ArrowFunction;
  node: ts.CallExpression;
  checker: ts.TypeChecker;
  fields: ReadonlyMap<string, string>;
  result: string;
  path: string;
};
type ProjectedCall = { call: ProofCall; replacement: string };
export type { ProjectedCall, ProjectProofCallArguments };
