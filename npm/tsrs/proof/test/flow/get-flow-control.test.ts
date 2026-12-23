import { expect, test } from "vite-plus/test";
import getFlowFixture from "./get-flow-fixture";
test("short circuit and fallback use different conditions", () => {
  const { get } = getFlowFixture({ code: "(o, alt) => o?.value ?? alt" });
  expect(get("select PropertyAccessExpression").tree).toEqual({
    test: "nullish o",
    yes: "short circuit",
    no: "evaluate o?.value",
  });
  expect(get("select BinaryExpression").tree).toEqual({
    test: "nullish o?.value",
    yes: "evaluate alt",
    no: "retain o?.value",
  });
});
test("a default argument is evaluated only when the input is undefined", () => {
  const { get } = getFlowFixture({ code: "(input=load())=>input" });
  expect(get("select Parameter").tree).toEqual({
    test: "undefined input",
    yes: "evaluate load()",
    no: "keep supplied input",
  });
});
test("an async iterator step may complete without entering the body", () => {
  const { get } = getFlowFixture({
    code: "async (items)=>{for await (const item of items) {use(item);}}",
  });
  expect(get("select ForOfStatement").tree).toEqual({
    test: "async next has item items",
    yes: "bind const item then execute use(item);",
    no: "exit loop",
  });
});
