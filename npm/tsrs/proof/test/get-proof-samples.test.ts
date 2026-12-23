import { describe, expect, it } from "vite-plus/test";
import type { ReplayPolicy } from "../src/proof-workspace.types";
import getProofSamples from "../src/get-proof-samples";

const policy: ReplayPolicy = {
  name: "decision",
  parameters: [
    ["enabled", "boolean"],
    ["target", "string"],
    ["size", "number"],
  ],
  path: "decision.tsx",
  resultType: "boolean",
  namedArguments: true,
};
describe("getProofSamples", () => {
  it("uses only safe integers and preserves ordering, Unicode and literal boundaries", () => {
    const [flags, targets, numbers] = getProofSamples({
      policy,
      constants: new Set<number | string>([
        100,
        "cjs",
        Number.MAX_SAFE_INTEGER,
        Number.MIN_SAFE_INTEGER,
      ]),
    });
    expect(flags).toEqual([false, true]);
    expect(targets).toEqual(
      expect.arrayContaining(["", "cjs", "CJS", "cjs ", "\u{1F527}"]),
    );
    expect(numbers).toEqual(
      expect.arrayContaining([
        99,
        100,
        101,
        Number.MAX_SAFE_INTEGER,
        Number.MIN_SAFE_INTEGER,
      ]),
    );
    expect(numbers.every(Number.isSafeInteger)).toBe(true);
    expect(new Set(numbers).size).toBe(numbers.length);
  });
});
