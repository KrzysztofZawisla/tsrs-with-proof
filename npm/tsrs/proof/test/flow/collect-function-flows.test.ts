import { expect, test } from "vite-plus/test";
import fixture from "../proof-workspace.fixture";
import type { ProofInventory } from "../../src/proof-workspace.types";
import collectFunctionFlows from "../../src/flow/collect-function-flows";
const setup = ({ functions }: { functions: number }) => {
  const { files, checker } = fixture({
    "/src/example.tsx":
      "const example=(xs) => xs.map((x) => x.name).map((text)=>text);",
  });
  const [file] = files;
  const inventory: ProofInventory = {
    units: [],
    modules: [
      {
        path: file.path,
        scope: file.scope,
        kind: file.kind,
        functions,
        decisions: 0,
        contracts: [],
        calls: {},
        imports: [],
        guardFingerprint: "",
        discardedCalls: [],
        callFingerprints: {},
      },
    ],
  };
  return { file, inventory, checker };
};
test("indexes each lexical owner once and distinguishes sibling callbacks", () => {
  const { file, inventory, checker } = setup({ functions: 3 });
  const flows = collectFunctionFlows({
    checker,
    files: [file, { ...file, kind: "test" }, { ...file, kind: "declaration" }],
    inventory,
  });
  expect(
    flows.map(({ id, depth }) => {
      return [id, depth];
    }),
  ).toEqual([
    ["example#1", 0],
    ["example#1/map callback#1", 1],
    ["example#1/map callback#2", 1],
  ]);
  expect(flows[1].sites).toContainEqual(
    expect.objectContaining({
      kind: "return via return",
      tree: "value x.name",
    }),
  );
  expect(flows[2].sites).toContainEqual(
    expect.objectContaining({ kind: "return via return", tree: "value text" }),
  );
});
test("a missing or over-counted owner cannot disappear from the totals", () => {
  const { file, inventory, checker } = setup({ functions: 2 });
  expect(() => {
    collectFunctionFlows({ checker, files: [file], inventory });
  }).toThrow("Function coverage mismatch");
  expect(() => {
    collectFunctionFlows({
      checker,
      files: [file],
      inventory: { units: [], modules: [] },
    });
  }).toThrow("Unindexed source");
});
