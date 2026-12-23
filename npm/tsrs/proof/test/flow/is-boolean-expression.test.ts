import { expect, test } from "vite-plus/test";
import ts from "typescript";
import getFlowFixture from "./get-flow-fixture";
import isBooleanExpression from "../../src/flow/is-boolean-expression";
test.each([
  { code: "(x) => x as boolean", expected: false },
  { code: "(x) => !!x", expected: true },
  { code: "(x,y) => x && y === 1", expected: false },
  { code: "(x,y) => x > 0 && !y", expected: true },
  { code: "(x,y) => x in y", expected: true },
  { code: "(x,y) => x || y", expected: false },
  { code: "(x) => x + 1", expected: false },
])("recognizes the runtime result of $code", ({ code, expected }) => {
  const { owner } = getFlowFixture({ code });
  if (!ts.isExpression(owner.body)) {
    throw new Error("Expected an expression");
  }
  expect(isBooleanExpression({ node: owner.body })).toBe(expected);
});
