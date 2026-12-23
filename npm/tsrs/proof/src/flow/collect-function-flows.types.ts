import type ts from "typescript";
import type { ProofInventory, WorkspaceSource } from "../proof-workspace.types";
type CollectFunctionFlowsArguments = {
  files: WorkspaceSource[];
  checker: ts.TypeChecker;
  inventory: ProofInventory;
};
export type { CollectFunctionFlowsArguments };
