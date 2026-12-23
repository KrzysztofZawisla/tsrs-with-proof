import { expect, test } from "vite-plus/test";
import getFlowFixture from "./get-flow-fixture";
test("accounts for direct actions without charging a nested callback", () => {
  const example = getFlowFixture({
    code: "async (list) => {list.map(() => write()); let n=0; for(const item of list){n++;await send(item);} if(!n){throw new Error();} return n;}",
  });
  expect(example.describe("direct actions")).toEqual([
    "direct actions",
    1,
    [{ actions: [2, 0, 0, 1] }],
  ]);
  expect(example.describe("loop actions")).toEqual([
    "loop actions",
    1,
    [{ actions: [1, 1, 1, 0] }],
  ]);
});
test("a reference forwarder has no write or call allowance", () => {
  const example = getFlowFixture({ code: "(value) => value" });
  expect(example.describe("direct actions")).toEqual([
    "direct actions",
    1,
    [{ actions: [0, 0, 0, 0] }],
  ]);
  const mutated = getFlowFixture({
    code: "(value) => {value.active=true;return value;}",
  });
  expect(mutated.describe("direct actions")).toEqual([
    "direct actions",
    1,
    [{ actions: [0, 1, 0, 0] }],
  ]);
});
