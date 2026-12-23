import { expect, test } from "vite-plus/test";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import getFlowFixture from "./get-flow-fixture";
import verifyFunctionFlows from "../../src/flow/verify-function-flows";
test("links the independent solver result to each checked source location", () => {
  const { flow } = getFlowFixture({ code: '(entry)=>entry.family==="IPv4"' });
  const directory = mkdtempSync(join(tmpdir(), "function-evidence-"));
  try {
    const spec = {
      version: 1,
      modules: {
        [flow.path]: {
          [flow.id]: [
            ["direct actions", 1, [{ actions: [0, 0, 0, 0] }]],
            ["bind entry", 1, ["argument 0"]],
            [
              "return via return",
              1,
              [true, '+1 text ["entry.family","IPv4"]'],
              [false, '-1 text ["entry.family","IPv4"]'],
            ],
          ],
        },
      },
    };
    writeFileSync(join(directory, "proofs.json"), JSON.stringify(spec));
    const evidence = verifyFunctionFlows({
      flows: [flow],
      directory,
      contractDirectory: directory,
    });
    expect(evidence.programs).toBe(3);
    expect(evidence.bindings).toBe(1);
    expect(evidence.contractDigests[flow.path]).toMatch(/^[a-f0-9]{64}$/);
    expect(evidence.quality).toEqual({
      independent: 3,
      conditional: 0,
      assumptions: 0,
      trusted: 0,
    });
    expect(evidence.functions[0].proved).toBe(3);
    const witness = evidence.functions[0].proofs[2];
    expect(witness.kind).toBe("return via return");
    expect(witness.tests).toEqual(['1 text ["entry.family","IPv4"]']);
    expect(witness.input).toContain('condition0 === "IPv4"');
    expect(witness.goals).toBeGreaterThanOrEqual(2);
    expect(evidence.functions[0].goals).toBe(evidence.goals);
  } finally {
    rmSync(directory, { recursive: true, force: true });
  }
}, 30000);
