import type ts from "typescript";

type ProofKind =
  | "production"
  | "example"
  | "documentation"
  | "tooling"
  | "test"
  | "declaration";
type WorkspaceSource = {
  source: ts.SourceFile;
  path: string;
  scope: string;
  kind: ProofKind;
};
type ProofWorkspace = {
  program: ts.Program;
  checker: ts.TypeChecker;
  files: WorkspaceSource[];
};
type ProofCall = {
  target: ts.Symbol;
  name: string;
  signature: string;
  line: number;
};
type ScalarType = "boolean" | "number" | "string";
type ReplayPolicy = {
  path: string;
  name: string;
  parameters: [string, ScalarType][];
  resultType: ScalarType;
  namedArguments: boolean;
};
type ProofUnit = {
  replay: ReplayPolicy;
  optionsSignature?: string;
  hasPrecondition: boolean;
  call?: ProofCall;
  name: string;
  path: string;
  line: number;
  input: string;
  symbol: ts.Symbol;
};
type ProofModule = {
  path: string;
  scope: string;
  kind: ProofKind;
  functions: number;
  decisions: number;
  contracts: string[];
  calls: Record<string, number>;
  imports: string[];
  guardFingerprint: string;
  discardedCalls: string[];
  callFingerprints: Record<string, string>;
};
type ProofInventory = { units: ProofUnit[]; modules: ProofModule[] };
export type {
  ProofCall,
  ProofInventory,
  ProofKind,
  ProofModule,
  ProofUnit,
  ProofWorkspace,
  ReplayPolicy,
  ScalarType,
  WorkspaceSource,
};
