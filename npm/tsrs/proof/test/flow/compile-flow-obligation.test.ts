import { expect, test } from "vite-plus/test";
import type { Contract } from "../../src/flow/flow.types";
import getFlowFixture from "./get-flow-fixture";
import compileFlowObligation from "../../src/flow/compile-flow-obligation";

const checked = (contract: Contract) => {
  const { flow, get } = getFlowFixture({ code: "(on,x,y) => on ? x : y" });
  return compileFlowObligation({
    owner: flow,
    site: get("return via return"),
    contract,
    index: 4,
  });
};
test("uses a separate source of postconditions and allows reference aliases", () => {
  const unit = checked([
    "return via return",
    ["value y", "+1 truth on"],
    ["value x", "-1 truth on"],
  ]);
  expect(unit.input).toContain("// @ensures (condition0) => result == value0");
  expect(unit.input).toContain(
    "if (condition0) { return value1; } return value0;",
  );
  expect(unit.ports).toEqual(["value y", "value x"]);
  expect(unit.input).not.toContain("@requires");
});
test("rejects uncovered, overlapping and contradictory case tables", () => {
  expect(() => {
    checked(["return via return", ["value x", "+1 truth on"]]);
  }).toThrow("Incomplete");
  expect(() => {
    checked(["return via return", ["value x", "+1 truth on"], ["value y"]]);
  }).toThrow("Overlapping");
  expect(() => {
    checked(["return via return", ["value x", "+1 truth on", "-1 truth on"]]);
  }).toThrow("repeated");
});
test("never inserts a data string from a port as a proof directive", () => {
  const unit = checked(["return via return", ["value x\n// @trusted"]]);
  expect(unit.input).not.toContain("@trusted");
  expect(unit.ports[0]).toBe("value x\n// @trusted");
});
