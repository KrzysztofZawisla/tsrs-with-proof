import { expect, test } from "vite-plus/test";
import getFlowFixture from "./get-flow-fixture";

test("template length uses UTF-16 and the converted operand", () => {
  const example = getFlowFixture({ code: "(name) => `🚀${name}/`" });
  expect(example.describe("template length")).toEqual([
    "template length",
    1,
    [{ constant: 3, terms: ["+length after conversion 1 name"] }],
  ]);
});
test("the integer projection retains the direction of subtraction", () => {
  const example = getFlowFixture({ code: "(a, b) => b.length - a.length" });
  expect(example.describe("safe integer result")).toEqual([
    "safe integer result",
    1,
    [{ constant: 0, terms: ["+left b.length", "-right a.length"] }],
  ]);
});
test("literal concatenation has no integer postcondition", () => {
  const example = getFlowFixture({ code: '(file) => "source/" + file' });
  expect(
    example.flow.sites.map(({ kind }) => {
      return kind;
    }),
  ).not.toContain("safe integer result");
});

test("left-associated text concatenation does not have a numeric contract", () => {
  const example = getFlowFixture({
    code: '(name, options) => (name + ": ") + options.get(name)',
  });
  expect(
    example.flow.sites.some(({ kind }) => {
      return kind === "safe integer result";
    }),
  ).toBe(false);
});
