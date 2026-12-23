import type { ScalarType } from "./proof-workspace.types";

type RuntimeScalar = boolean | number | string;
type FormulaContext = Readonly<Record<string, RuntimeScalar>>;
type FormulaValue = boolean | bigint | string;
type ReadValue = (context: FormulaContext) => FormulaValue;
type CompileProofFormulaArguments = {
  formula: unknown;
  symbols: ReadonlyMap<string, ScalarType>;
  constants: Set<number | string>;
};
export type {
  CompileProofFormulaArguments,
  FormulaContext,
  FormulaValue,
  ReadValue,
  RuntimeScalar,
};
