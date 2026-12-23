import { expect, test } from "vite-plus/test";
import type { Contract } from "../../src/flow/flow.types";
import getFlowFixture from "./get-flow-fixture";
import prepareFlowSlices from "../../src/flow/prepare-flow-slices";
const { get, flow } = getFlowFixture({
  code: "(a,b,c,d)=>{if(a) return 1; if(b) return 2; if(c) return 3; if(d) return 4; return 5;}",
});
const site = get("completion sync");
const approved: Contract = [
  "completion sync",
  [{ constant: 1, terms: [] }, "+1 truth a"],
  [{ constant: 2, terms: [] }, "-1 truth a", "+1 truth b"],
  [{ constant: 3, terms: [] }, "-1 truth a", "-1 truth b", "+1 truth c"],
  [
    { constant: 4, terms: [] },
    "-1 truth a",
    "-1 truth b",
    "-1 truth c",
    "+1 truth d",
  ],
  [
    { constant: 5, terms: [] },
    "-1 truth a",
    "-1 truth b",
    "-1 truth c",
    "-1 truth d",
  ],
];
test("keeps both complementary regions without introducing assumptions", () => {
  const units = prepareFlowSlices({
    owner: flow,
    site,
    contract: approved,
    index: 7,
  });
  expect(
    units.map(({ name, fixed }) => {
      return [name, fixed];
    }),
  ).toEqual([
    ["flow7", ["+1 truth a"]],
    ["flow8", ["-1 truth a", "+1 truth b"]],
    ["flow9", ["-1 truth a", "-1 truth b"]],
  ]);
  expect(units[0].input).toContain("let total = 1;");
  expect(units[2].tests).toHaveLength(2);
  expect(units[2].input).toContain("let total = 5;");
  expect(
    units.every(({ input }) => {
      return !input.includes("@requires") && !input.includes("@assume");
    }),
  ).toBe(true);
});
test("an incomplete table cannot become complete after restricting a branch", () => {
  const [name, ...rows] = approved;
  expect(() => {
    prepareFlowSlices({
      owner: flow,
      site,
      contract: [name, ...rows.slice(1)],
      index: 0,
    });
  }).toThrow("Incomplete local contract");
});
test("does not specialize a changed implementation using a guard from its specification", () => {
  const changed = getFlowFixture({
    code: "(a,b,c,d)=>{if(!a) return 1; if(b) return 2; if(c) return 3; if(d) return 4; return 5;}",
  });
  const units = prepareFlowSlices({
    owner: changed.flow,
    site: changed.get("completion sync"),
    contract: approved,
    index: 0,
  });
  expect(units[0].input).toContain("@ensures result == (1)");
  expect(units[0].input).toContain("let total = 2;");
  expect(units.at(-1)?.input).toContain("let total = 1;");
});
