import type ts from "typescript";
import type { ScalarType } from "../proof-workspace.types";

// The leaves denote a literal Boolean or a symbolic value/completion. Two
// different ports may have the same value. No injectivity of JS references,
// purity of a getter or success of an external call is assumed.
type Quantity = { constant: number; terms: string[] };
type Transfer =
  string | boolean | Quantity | { literal: string } | { actions: number[] };
type Selection =
  | Transfer
  | {
      test: string;
      yes: Selection;
      no: Selection;
    };
type Select = { expression: ts.Expression; yes: Selection; no: Selection };
type Render = (node: ts.Node) => string;
type FlowFunction = ts.FunctionLikeDeclaration & { body: ts.ConciseBody };
type Frame = { shape: "record" | "tuple"; origins: string[]; index: number };
type PolicyInput = {
  path: string;
  name: string;
  parameter: string;
  type: ScalarType;
  index: number;
};
type FlowSite = {
  policy?: PolicyInput;
  frame?: Frame;
  kind: string;
  line: number;
  tree: Selection;
};
type FunctionFlow = {
  path: string;
  id: string;
  line: number;
  column: number;
  depth: number;
  sites: FlowSite[];
};
type Clause = [Transfer, ...string[]];
type Contract = [string, ...Clause[]];
type Rule = [string, number, ...Clause[]];
type FunctionContracts = Record<string, Record<string, Rule[]>>;
type FunctionProfile = {
  path: string;
  id: string;
  depth: number;
  line: number;
  column: number;
  available: number;
  proofs: (Omit<Obligation, "path" | "id"> & { goals: number })[];
  proved: number;
  goals: number;
};
type FlowEvidence = {
  functions: FunctionProfile[];
  programs: number;
  rules: number;
  contractDigests: Record<string, string>;
  quality: {
    independent: number;
    conditional: number;
    assumptions: number;
    trusted: number;
  };
  goals: number;
  branches: number;
  effects: number;
  values: number;
  quantities: number;
  actionBudgets: number;
  bindings: number;
  completions: number;
  policyCalls: number;
  policyInputs: number;
};
type Obligation = {
  policy?: PolicyInput;
  fixed?: string[];
  ordinal: number;
  name: string;
  path: string;
  id: string;
  line: number;
  kind: string;
  input: string;
  ports: string[];
  tests: string[];
};

export type {
  Clause,
  Contract,
  FlowEvidence,
  FlowFunction,
  FlowSite,
  Frame,
  FunctionContracts,
  FunctionFlow,
  FunctionProfile,
  Obligation,
  Quantity,
  Render,
  Rule,
  Select,
  Selection,
  Transfer,
};
