import { expect, test } from "vite-plus/test";
import getFlowFixture from "./get-flow-fixture";
test("an early exit skips the following call", () => {
  const example = getFlowFixture({
    code: "(failed) => {if(failed){return false;} submit(); return true;}",
  });
  expect(example.describe("branch visits")).toEqual([
    "branch visits",
    1,
    [{ constant: 0, terms: ["+1 return false"] }, "+truth failed"],
    [{ constant: 0, terms: ["+1 call submit"] }, "-truth failed"],
  ]);
});
test("preserves index and order even for repeated calls", () => {
  const example = getFlowFixture({
    code: "() => {open(); send(); send(); close();}",
  });
  expect(example.describe("sequence")).toEqual([
    "sequence",
    1,
    [
      {
        constant: 0,
        terms: [
          "+1 call open",
          "+2 call send",
          "+3 call send",
          "+4 call close",
        ],
      },
    ],
  ]);
});
