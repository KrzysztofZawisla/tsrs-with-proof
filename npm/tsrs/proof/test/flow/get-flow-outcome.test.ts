import { expect, test } from "vite-plus/test";
import getFlowFixture from "./get-flow-fixture";
test("ties the final outcome to every earlier guard and the fallback", () => {
  const { describe } = getFlowFixture({
    code: "(v) => {if (v===undefined) return true; if (isString(v)) return matches(v); return v;}",
  });
  expect(describe("completion sync")).toEqual([
    "completion sync",
    1,
    [true, "+1 strict v === undefined"],
    ["value matches(v)", "-1 strict v === undefined", "+1 truth isString(v)"],
    ["value v", "-1 strict v === undefined", "-1 truth isString(v)"],
  ]);
});
test("the return reuses an immutable reference after a write", () => {
  const { get } = getFlowFixture({
    code: "(o) => { const saved = o.current; o.current = {}; return saved; }",
  });
  expect(get("completion sync").tree).toBe(
    "captured saved from value o.current",
  );
});
test("inner aliases cannot overwrite the outer binding", () => {
  const { get } = getFlowFixture({
    code: "(ok,a,b) => {const result=a;if(ok) {const result=b; return result;} return result;}",
  });
  expect(get("completion sync").tree).toEqual({
    test: "1 truth ok",
    yes: "captured result from value b",
    no: "captured result from value a",
  });
});
test("distinguishes rejection, explicit async return and fall-through", () => {
  const { get } = getFlowFixture({
    code: "async (fail,ok,e) => {if (fail) throw e; if (ok) return true;}",
  });
  expect(get("completion async").tree).toEqual({
    test: "1 truth fail",
    yes: "reject e",
    no: { test: "1 truth ok", yes: true, no: "undefined" },
  });
});
test.each([
  "(xs)=>{for(const x of xs){if(x) return x;}return null;}",
  "(ok)=>{if(ok){try{return true;}finally{return false;}}return false;}",
])("does not bypass unsupported control flow in %s", (code) => {
  const { flow } = getFlowFixture({ code });
  expect(
    flow.sites.some(({ kind }) => {
      return kind.startsWith("completion ");
    }),
  ).toBe(false);
});

test("a later read cannot use the saved reference contract", () => {
  const { flow } = getFlowFixture({
    code: "(o) => {const saved=o.current; o.current={}; return o.current;}",
  });
  expect(
    flow.sites.some(({ kind }) => {
      return kind === "completion sync";
    }),
  ).toBe(false);
});
