import { expect, test } from "vite-plus/test";
import getFlowFixture from "./get-flow-fixture";

test("rejecting an awaited operation enters the local catch", () => {
  const example = getFlowFixture({
    code: "async () => {try { await load(); } catch { await backup(); } finally { await finish(); }}",
  });
  const handlers = example.flow.sites
    .filter((site) => {
      return site.kind === "effect AwaitExpression";
    })
    .map((site) => {
      return site.tree;
    });
  expect(handlers).toEqual([
    {
      test: "fulfilled",
      yes: "resume with load()",
      no: "catch TryStatement 1 rejection of load()",
    },
    {
      test: "fulfilled",
      yes: "resume with backup()",
      no: "finally TryStatement 1 then reject rejection of backup()",
    },
    {
      test: "fulfilled",
      yes: "resume with finish()",
      no: "reject rejection of finish()",
    },
  ]);
});
test("invocation, loss of a returned value and assignment have different transfers", () => {
  const example = getFlowFixture({
    code: "(x) => {x.result = run(x); save(x); return next(x);}",
  });
  expect(example.describe("effect BinaryExpression")).toEqual([
    "effect BinaryExpression",
    1,
    ["discard value of x.result=run(x)", "+normal"],
    ["throw error of x.result=run(x)", "-normal"],
  ]);
  const calls = example.flow.sites
    .filter(({ kind }) => {
      return kind === "effect CallExpression";
    })
    .map(({ tree }) => {
      return tree;
    });
  expect(calls).toContainEqual({
    test: "normal",
    yes: "discard value of save(x)",
    no: "throw error of save(x)",
  });
  expect(calls).toContainEqual({
    test: "normal",
    yes: "return value of next(x)",
    no: "throw error of next(x)",
  });
});
