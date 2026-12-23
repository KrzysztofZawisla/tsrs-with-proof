import { expect, test } from "vite-plus/test";
import getFlowFixture from "./get-flow-fixture";
test("a fallback retains the selected reference through a type assertion", () => {
  const { get } = getFlowFixture({
    code: "(value, other) => value ?? (other as object)",
  });
  expect(get("return via return").tree).toEqual({
    test: "1 nullish value",
    yes: "value other",
    no: "value value",
  });
});
test("a strict inequality preserves the polarity of a text comparison", () => {
  const { describe } = getFlowFixture({
    code: '(kind) => kind !== "modern" ? "legacy" : "modern"',
  });
  expect(describe("return via return")).toEqual([
    "return via return",
    1,
    [{ literal: "modern" }, '+1 text ["kind","modern"]'],
    [{ literal: "legacy" }, '-1 text ["kind","modern"]'],
  ]);
});
test("returning a promise and awaiting it expose different values", () => {
  const awaited = getFlowFixture({ code: "async (v) => await v" });
  const returned = getFlowFixture({ code: "async (v) => v" });
  expect(awaited.get("return via async return").tree).toBe("fulfilled v");
  expect(returned.get("return via async return").tree).toBe("value v");
});
