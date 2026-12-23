import { describe, expect, it } from "vite-plus/test";
import type { ReplayPolicy } from "../src/proof-workspace.types";
import replayProofPolicy from "../src/replay-proof-policy";

const policy: ReplayPolicy = {
  name: "choose",
  path: "choose.tsx",
  parameters: [
    ["active", "boolean"],
    ["allowed", "boolean"],
  ],
  resultType: "boolean",
  namedArguments: true,
};
const contract = {
  total: true,
  arithmetic: "Kernel",
  requires: [{ Var: "active" }],
  ensures: [
    { Implies: [{ Var: "allowed" }, { Var: "result" }] },
    { Implies: [{ Not: { Var: "allowed" } }, { Not: { Var: "result" } }] },
  ],
};
describe("replayProofPolicy", () => {
  it("excludes out-of-domain samples and invokes the real object signature", () => {
    const inputs: unknown[] = [];
    const report = replayProofPolicy({
      policy,
      contract,
      invoke: (args) => {
        inputs.push(args);
        expect(Object.isFrozen(args)).toBe(true);
        return typeof args === "object" && args.allowed;
      },
    });
    expect(inputs).toEqual([
      { active: true, allowed: false },
      { active: true, allowed: true },
    ]);
    expect(report).toMatchObject({
      tested: 2,
      outsidePreconditions: 2,
      mismatches: 0,
      failures: [],
    });
  });
  it("keeps a concrete witness with the violated postcondition and result", () => {
    const report = replayProofPolicy({
      policy,
      contract,
      invoke: () => {
        return true;
      },
    });
    expect(report).toMatchObject({
      tested: 2,
      mismatches: 1,
      failures: [
        { args: { active: true, allowed: false }, result: true, clause: 2 },
      ],
    });
  });
  it("uses a positional scalar only for a non-destructured policy", () => {
    const report = replayProofPolicy({
      policy: {
        ...policy,
        parameters: [["allowed", "boolean"]],
        namedArguments: false,
      },
      contract: { ...contract, requires: [] },
      invoke: (value) => {
        return value;
      },
    });
    expect(report).toMatchObject({ mismatches: 0, tested: 2 });
  });
  it("rejects a vacuous runtime sample", () => {
    expect(() => {
      replayProofPolicy({
        policy,
        contract: { ...contract, requires: [{ Const: false }] },
        invoke: () => {
          throw new Error("Unreachable");
        },
      });
    }).toThrow("No runtime sample");
  });
  it.each([NaN, Number.POSITIVE_INFINITY, Number.MAX_SAFE_INTEGER + 1, 0.5])(
    "rejects unsafe output %s",
    (value) => {
      expect(() => {
        replayProofPolicy({
          policy: { ...policy, resultType: "number" },
          contract: { ...contract, ensures: [{ Const: true }] },
          invoke: () => {
            return value;
          },
        });
      }).toThrow("Invalid runtime result");
    },
  );
  it("propagates a thrown exception", () => {
    expect(() => {
      replayProofPolicy({
        policy,
        contract,
        invoke: () => {
          throw new Error("Unexpected exception");
        },
      });
    }).toThrow("Unexpected exception");
  });
  it("rejects a post-state variable in a precondition", () => {
    expect(() => {
      replayProofPolicy({
        policy,
        contract: { ...contract, requires: [{ Var: "result" }] },
        invoke: () => {
          return true;
        },
      });
    }).toThrow("Unknown or mistyped");
  });
  it("rejects a missing guarantee", () => {
    expect(() => {
      replayProofPolicy({
        policy,
        contract: { ...contract, ensures: [] },
        invoke: () => {
          return true;
        },
      });
    }).toThrow("Missing TSRS clauses");
  });
  it("checks the sample budget before invoking a policy", () => {
    const parameters: ReplayPolicy["parameters"] = Array.from(
      { length: 18 },
      (_, index) => {
        return ["flag" + index, "boolean"];
      },
    );
    expect(() => {
      replayProofPolicy({
        policy: { ...policy, parameters },
        contract: { ...contract, requires: [], ensures: [{ Const: true }] },
        invoke: () => {
          throw new Error("Unexpected call");
        },
      });
    }).toThrow("sample budget");
  });
});
