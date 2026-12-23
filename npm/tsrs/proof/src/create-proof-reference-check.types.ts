import type ts from "typescript";
import type { WorkspaceSource } from "./proof-workspace.types";

type CreateProofReferenceCheckArguments = {
  file: WorkspaceSource;
  checker: ts.TypeChecker;
  guarded: ReadonlyMap<ts.Symbol, string>;
  protectedSources: ReadonlyMap<ts.SourceFile, string>;
};

export type { CreateProofReferenceCheckArguments };
