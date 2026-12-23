import { expect, test } from "vite-plus/test";
import type { FunctionContracts, Rule } from "../../src/flow/flow.types";
import getFlowFixture from "./get-flow-fixture";
import prepareFlowObligations from "../../src/flow/prepare-flow-obligations";
const { flow } = getFlowFixture({ code: "(config) => config" });
const budget: Rule = ["direct actions", 1, [{ actions: [0, 0, 0, 0] }]];
const result: Rule = ["return via return", 1, ["value config"]];
const run = (rules: Rule[]) => {
  const parameter: Rule = ["bind config", 1, ["argument 0"]];
  const contracts: FunctionContracts = {
    [flow.path]: { [flow.id]: rules.length ? [parameter, ...rules] : rules },
  };
  return prepareFlowObligations({ flows: [flow], contracts });
};
test("requires both a behavioral rule and the complete effect allowance", () => {
  expect(run([budget, result])).toHaveLength(3);
  expect(() => {
    run([budget]);
  }).toThrow("behavior contract");
  expect(() => {
    run([result]);
  }).toThrow("action budgets");
  expect(() => {
    run([]);
  }).toThrow("Missing function contract");
});
test("rejects duplicate anchors and missing occurrences", () => {
  expect(() => {
    run([budget, result, result]);
  }).toThrow("missing or repeated");
  expect(() => {
    run([budget, ["return via return", 2, [false]]]);
  }).toThrow("missing or repeated");
});
test("detects removal and renaming of a contracted function", () => {
  const contracts: FunctionContracts = {
    [flow.path]: {
      [flow.id]: [budget, ["bind config", 1, ["argument 0"]], result],
      "other#1": [budget, result],
    },
  };
  expect(() => {
    prepareFlowObligations({ flows: [flow], contracts });
  }).toThrow("Removed or renamed");
});
