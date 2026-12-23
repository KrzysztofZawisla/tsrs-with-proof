import { expect, test } from "vite-plus/test";
import getFlowFixture from "./get-flow-fixture";
test("a parameter default belongs to the owner, a nested function body does not", () => {
  const { flow } = getFlowFixture({
    code: "(args=read())=>{const local=()=>write(); return args;}",
  });
  const calls = flow.sites.filter(({ kind }) => {
    return kind === "effect CallExpression";
  });
  expect(calls).toHaveLength(1);
  expect(JSON.stringify(calls[0])).toContain("read()");
  expect(JSON.stringify(calls[0])).not.toContain("write()");
});
test("an empty rejection handler models normal completion", () => {
  const { get } = getFlowFixture({ code: "() => {}" });
  expect(get("empty body").tree).toBe("undefined");
});
test("a body containing only unsupported statements does not get a vacuous budget", () => {
  expect(() => {
    getFlowFixture({ code: "() => {debugger;}" });
  }).toThrow("Missing observable transfer");
});
