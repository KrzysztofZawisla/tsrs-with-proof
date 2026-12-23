import { expect, test } from "vite-plus/test";
import getFlowFixture from "./get-flow-fixture";
test("delivers the exact array and call positions", () => {
  const example = getFlowFixture({
    code: "(error, data) => done(error, [data, error])",
  });
  expect(example.describe("argument to done [0/2]")).toEqual([
    "argument to done [0/2]",
    1,
    ["value error"],
  ]);
  expect(example.describe("array [1/2]")).toEqual([
    "array [1/2]",
    1,
    ["value error"],
  ]);
  expect(example.get("array [0/2]").frame).toEqual({
    shape: "tuple",
    origins: ["data", "error"],
    index: 0,
  });
});
test("records include data fields and avoid assuming a shape for spreads", () => {
  const plain = getFlowFixture({ code: "(key, item) => ({key, value: item})" });
  expect(plain.get("initialize value").frame).toEqual({
    shape: "record",
    origins: ["key", "item"],
    index: 1,
  });
  const merged = getFlowFixture({
    code: "(base, item) => ({...base, value:item})",
  });
  expect(merged.get("initialize value").frame).toBeUndefined();
  expect(merged.get("initialize value").tree).toBe("value item");
});
test("unknown iteration can change every argument position", () => {
  const example = getFlowFixture({ code: "(items) => call(1, ...items, 2)" });
  expect(
    example.flow.sites.some(({ kind }) => {
      return kind.startsWith("argument to ");
    }),
  ).toBe(false);
});
