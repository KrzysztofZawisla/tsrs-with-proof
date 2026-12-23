import { expect, test } from "vite-plus/test";
import getFlowFixture from "./get-flow-fixture";
test("an inner finally runs before a pending return reaches the outer finally", () => {
  const { get } = getFlowFixture({
    code: "async (v) => {try {try {return v;} finally {close();}} finally {release();}}",
  });
  expect(
    get(
      "return via finally TryStatement 2 then finally TryStatement 1 then async return",
    ).tree,
  ).toBe("value v");
});
test("continue crosses the switch but break stops at it", () => {
  const { get } = getFlowFixture({
    code: "(xs) => {for (const x of xs) {switch(x){case 0: continue;default: break;}}}",
  });
  expect(get("effect ContinueStatement").tree).toBe(
    "continue ForOfStatement 1",
  );
  expect(get("effect BreakStatement").tree).toBe("break SwitchStatement 2");
});
test("a throw from a catch reaches the outer handler", () => {
  const { get } = getFlowFixture({
    code: "() => {try {try {read();} catch (error) {throw error;} finally {close();}} catch {report();}}",
  });
  expect(
    get("throw via finally TryStatement 2 then catch TryStatement 1").tree,
  ).toBe("value error");
});
