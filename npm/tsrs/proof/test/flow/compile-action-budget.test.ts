import { expect, test } from "vite-plus/test";
import getFlowFixture from "./get-flow-fixture";
import compileActionBudget from "../../src/flow/compile-action-budget";
test("separates writes, calls, throws, and suspension weights", () => {
  const { flow, get } = getFlowFixture({
    code: "async (item) => { item.done = true; await update(item); throw item; }",
  });
  const unit = compileActionBudget({
    owner: flow,
    site: get("direct actions"),
    contract: ["direct actions", 1, [{ actions: [1, 1, 1, 1] }]],
    index: 1,
  });
  expect(unit.input).toContain(
    "1 * calls + 1 * writes + 1 * suspensions + 1 * exceptions",
  );
  expect(unit.input).toContain("writes + suspensions + calls + exceptions");
});
test.each([
  { actions: [-1, 0, 0, 0] },
  { actions: [1, 2, 3] },
  { actions: [0, 0, 0, 0.5] },
])("rejects invalid limits $actions", ({ actions }) => {
  const { flow, get } = getFlowFixture({ code: "() => false" });
  expect(() => {
    compileActionBudget({
      owner: flow,
      site: get("direct actions"),
      contract: ["direct actions", 1, [{ actions }]],
      index: 0,
    });
  }).toThrow("invalid action budget");
});
