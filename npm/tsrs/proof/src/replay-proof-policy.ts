import assert from "node:assert/strict";
import compileProofFormula from "./compile-proof-formula";
import type {
  FormulaContext,
  RuntimeScalar,
} from "./compile-proof-formula.types";
import getProofSamples from "./get-proof-samples";
import type {
  ReplayProofPolicyArguments,
  ReplayResult,
} from "./replay-proof-policy.types";

const replayProofPolicy = ({
  policy,
  contract,
  invoke,
  extraSamples,
}: ReplayProofPolicyArguments): ReplayResult => {
  const { name, path, parameters, resultType, namedArguments } = policy;
  const symbols = new Map(parameters);
  assert(
    parameters.length > 0 &&
      parameters.length === symbols.size &&
      !symbols.has("result"),
    "Invalid proof parameters",
  );
  assert(
    namedArguments || parameters.length === 1,
    "Expected one scalar parameter",
  );
  assert(
    contract &&
      typeof contract === "object" &&
      "arithmetic" in contract &&
      contract.arithmetic === "Kernel" &&
      "total" in contract &&
      contract.total === true,
    "Expected a total kernel contract",
  );
  assert(
    "requires" in contract &&
      Array.isArray(contract.requires) &&
      "ensures" in contract &&
      Array.isArray(contract.ensures) &&
      contract.ensures.length > 0,
    "Missing TSRS clauses",
  );
  const constants = new Set<number | string>();
  const compile = (formula: unknown) => {
    return compileProofFormula({ formula, symbols, constants });
  };
  const requires = contract.requires.map(compile);
  symbols.set("result", resultType);
  const ensures = contract.ensures.map(compile);
  const samples = getProofSamples({ policy, constants, extraSamples });
  // Bound the Cartesian product before invoking the first case. Exceeding
  // the budget must never silently turn a comparison into a partial success.
  let combinations = 1;
  for (const domain of samples) {
    combinations *= domain.length;
  }
  const maxCombinations = 200000;
  assert(
    combinations <= maxCombinations,
    name + " exceeds the runtime sample budget of " + maxCombinations,
  );
  const summary: ReplayResult = {
    name,
    path,
    tested: 0,
    outsidePreconditions: 0,
    mismatches: 0,
    failures: [],
  };
  const compare = (args: FormulaContext): void => {
    if (
      !requires.every((check) => {
        return check(args);
      })
    ) {
      summary.outsidePreconditions++;
      return;
    }
    const result = invoke(namedArguments ? args : args[parameters[0][0]]);
    assert(
      typeof result === "boolean" ||
        typeof result === "string" ||
        (typeof result === "number" && Number.isSafeInteger(result)),
      "Invalid runtime result for " + name,
    );
    assert.equal(
      typeof result,
      resultType,
      "Unexpected return type for " + name,
    );
    summary.tested++;
    const environment = { ...args, result };
    const mismatch = ensures.findIndex((check) => {
      return !check(environment);
    });
    if (mismatch < 0) {
      return;
    }
    summary.mismatches++;
    if (summary.failures.length < 3) {
      summary.failures.push({ args, result, clause: mismatch + 1 });
    }
  };
  const values: Record<string, RuntimeScalar> = Object.create(null);
  const visit = (index: number): void => {
    if (index === samples.length) {
      compare(Object.freeze({ ...values }));
      return;
    }
    for (const value of samples[index]) {
      values[parameters[index][0]] = value;
      visit(index + 1);
    }
  };
  visit(0);
  assert(
    summary.tested > 0,
    "No runtime sample met the preconditions of " + name,
  );
  assert.equal(summary.tested + summary.outsidePreconditions, combinations);
  return summary;
};
export default replayProofPolicy;
