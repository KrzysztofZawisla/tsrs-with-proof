import { expect, test } from "vite-plus/test";
import ts from "typescript";
import getFlowFixture from "./get-flow-fixture";
import createFlowRenderer from "../../src/flow/create-flow-renderer";
test("type assertions, comments and spacing do not rename a source", () => {
  const { describeNode, owner } = getFlowFixture({
    code: '(x) => { /** explanation */ return (x as string) + "a b"; }',
  });
  expect(describeNode(owner.body)).toBe('{return(x)+"a b";}');
});
test("literals preserve internal spaces and consecutive operators stay separate", () => {
  const { describeNode, owner } = getFlowFixture({
    code: '(x) => x + +x + "a  b"',
  });
  const text = describeNode(owner.body);
  expect(text).toContain("+ +");
  expect(text).toContain('"a  b"');
  expect(describeNode(owner.body)).toBe(text);
});
test("a callback reference does not inline a nested body", () => {
  const { source, owner } = getFlowFixture({
    code: "(x) => x.map((i) => i.private)",
  });
  if (!ts.isCallExpression(owner.body)) {
    throw new Error("Missing call");
  }
  const { describeNode } = createFlowRenderer({
    source,
    names: new Map([[owner.body.arguments[0], "mapper#1"]]),
  });
  expect(describeNode(owner.body)).toBe("x.map(〈mapper#1〉)");
});
