import { expect, test } from "vite-plus/test";
import getFlowFixture from "./get-flow-fixture";
test("each row states a complete path and preserves the selected origin", () => {
  const { describe } = getFlowFixture({ code: "(a,b,c) => a ? b ? a : b : c" });
  expect(describe("return via return")).toEqual([
    "return via return",
    1,
    ["value a", "+1 truth a", "+1 truth b"],
    ["value b", "+1 truth a", "-1 truth b"],
    ["value c", "-1 truth a"],
  ]);
});
test("loop and function counts are proposed independently", () => {
  const { describe } = getFlowFixture({
    code: "async (xs) => {const result = []; for (const x of xs) result.push(await task(x)); return result;}",
  });
  expect(describe("direct actions")).toEqual([
    "direct actions",
    1,
    [{ actions: [0, 0, 0, 0] }],
  ]);
  expect(describe("loop actions")).toEqual([
    "loop actions",
    1,
    [{ actions: [2, 0, 1, 0] }],
  ]);
});
