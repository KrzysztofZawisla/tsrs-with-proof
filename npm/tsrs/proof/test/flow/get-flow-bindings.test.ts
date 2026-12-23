import { expect, test } from "vite-plus/test";
import getFlowFixture from "./get-flow-fixture";
test("uses the caller's position even when a parameter is renamed", () => {
  const { get } = getFlowFixture({
    code: "(stats,error) => done(error,stats)",
  });
  expect(get("bind error").tree).toBe("argument 1");
  expect(get("bind stats").tree).toBe("argument 0");
  expect(get("bind stats").frame?.index).toBe(0);
});
test("handles object aliases, default expressions and rest exclusions", () => {
  const { get } = getFlowFixture({
    code: "({active:enabled=false, ...other})=>enabled",
  });
  expect(get("bind enabled").tree).toEqual({
    test: "undefined read active at 0 of argument 0",
    yes: "default false",
    no: "read active at 0 of argument 0",
  });
  expect(get("bind other").tree).toBe(
    'own enumerable rest excluding ["active"] of argument 0',
  );
});
test("a skipped item still consumes an iterator step", () => {
  const { get } = getFlowFixture({ code: "([,second,...rest])=>second" });
  expect(get("bind second").tree).toBe("iterator step 1 of argument 0");
  expect(get("bind rest").tree).toBe("iterator remainder from 2 of argument 0");
});
test("binds a nested member of the fallback only on the undefined arm", () => {
  const { get } = getFlowFixture({ code: "({options:{key}}=fallback())=>key" });
  expect(get("bind key").tree).toEqual({
    test: "undefined argument 0",
    yes: "read key at 0 of read options at 0 of default fallback()",
    no: "read key at 0 of read options at 0 of argument 0",
  });
});
