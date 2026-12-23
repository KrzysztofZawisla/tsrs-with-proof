import { expect, test } from "vite-plus/test";
import getFlowFixture from "./get-flow-fixture";

test("negation and short circuiting preserve operand values", () => {
  const input = getFlowFixture({ code: "(x, y) => x && y" });
  expect(input.describe("return via return")).toEqual([
    "return via return",
    1,
    ["value y", "+1 truth x"],
    ["value x", "-1 truth x"],
  ]);
  const combined = getFlowFixture({
    code: '(entry) => entry.family === "IPv4" && !entry.internal',
  });
  expect(combined.describe("return via return")).toEqual([
    "return via return",
    1,
    [false, '+1 text ["entry.family","IPv4"]', "+1 truth entry.internal"],
    [true, '+1 text ["entry.family","IPv4"]', "-1 truth entry.internal"],
    [false, '-1 text ["entry.family","IPv4"]'],
  ]);
});
test("each getter evaluation is a distinct observation", () => {
  const input = getFlowFixture({
    code: "(o) => {if(o.ready && o.ready){return o;} return null;}",
  });
  const testRule = JSON.stringify(input.describe("select IfStatement"));
  expect(testRule).toContain("1 truth o.ready");
  expect(testRule).toContain("2 truth o.ready");
});
test("an assertion does not coerce its operand to a Boolean", () => {
  const input = getFlowFixture({ code: "(v, alt) => (v as boolean) || alt" });
  expect(input.describe("return via return")).toEqual([
    "return via return",
    1,
    ["value (v)", "+1 truth v"],
    ["value alt", "-1 truth v"],
  ]);
});
