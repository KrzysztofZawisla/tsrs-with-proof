import { expect, test } from "vite-plus/test";
import { mkdtempSync, readFileSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import type { Rule } from "../../src/flow/flow.types";
import prepareFlowObligations from "../../src/flow/prepare-flow-obligations";
import getFlowFixture from "./get-flow-fixture";
import runFlowBatch from "../../src/flow/run-flow-batch";
const compile = ({ code }: { code: string }) => {
  const { flow } = getFlowFixture({ code });
  const rules: Rule[] = [
    ["bind reuse", 1, ["argument 0"]],
    ["bind current", 1, ["argument 1"]],
    ["bind next", 1, ["argument 2"]],
    ["direct actions", 1, [{ actions: [0, 0, 0, 0] }]],
    [
      "return via return",
      1,
      ["value current", "+1 truth reuse"],
      ["value next", "-1 truth reuse"],
    ],
  ];
  return prepareFlowObligations({
    flows: [flow],
    contracts: { [flow.path]: { [flow.id]: rules } },
  });
};
test("the strict kernel proves an inverted guard with exchanged branches", () => {
  const directory = mkdtempSync(join(tmpdir(), "proof-accepted-"));
  try {
    const units = compile({
      code: "(reuse,current,next) => !reuse ? next : current",
    });
    const result = runFlowBatch({
      directory,
      units,
      failurePath: join(directory, "failed.log"),
    });
    expect(result.quality.independent).toBe(5);
    expect(result.coverage.proved).toBeGreaterThanOrEqual(3);
  } finally {
    rmSync(directory, { recursive: true, force: true });
  }
}, 30000);
test.each([
  {
    code: "(reuse,next,current) => reuse ? current : next",
    kind: "bind current",
  },
  {
    code: "(reuse,current,next) => !reuse ? current : next",
    kind: "return via return",
  },
  {
    code: "(reuse,current,next) => reuse ? {...current} : next",
    kind: "return via return",
  },
  {
    code: "(reuse,current,next) => {current.changed=true; return reuse ? current : next;}",
    kind: "direct actions",
  },
])(
  "rejects a wrong $kind and maps the failure to its original owner",
  ({ code, kind }) => {
    const directory = mkdtempSync(join(tmpdir(), "proof-rejected-"));
    try {
      const units = compile({ code });
      const failurePath = join(directory, "failed.log");
      expect(() => {
        runFlowBatch({ directory, units, failurePath });
      }).toThrow("TSRS rejected the local contracts");
      const report = readFileSync(failurePath, "utf8");
      expect(report).toContain(
        "src/example.tsx(1) example#1 / " + kind + " #1",
      );
      expect(report).toMatch(/"proved":\s*false/);
    } finally {
      rmSync(directory, { recursive: true, force: true });
    }
  },
  30000,
);
