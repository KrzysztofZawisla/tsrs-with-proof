import { expect, test } from "vite-plus/test";
import collectProofInventory from "../../src/collect-proof-inventory";
import fixture from "../proof-workspace.fixture";
import collectFunctionFlows from "../../src/flow/collect-function-flows";

const collect = ({ argument }: { argument: string }) => {
  const workspace = fixture({
    "/policy.tsx":
      "// @ensures (result => active && !paused)\n// @total\nconst canRun=({active,paused}:{active:boolean;paused:boolean}):boolean=>{return active&&!paused;};export default canRun;",
    "/caller.tsx":
      'import ready from "./policy"; const start=(x)=>ready(' +
      argument +
      ");const canRun=(x)=>x;const other=(x)=>canRun(x);",
  });
  const inventory = collectProofInventory(workspace);
  return collectFunctionFlows({
    files: workspace.files,
    checker: workspace.checker,
    inventory,
  }).flatMap(({ sites }) => {
    return sites.filter(({ policy }) => {
      return Boolean(policy);
    });
  });
};
test("resolves aliases and orders a named argument by its policy signature", () => {
  const sites = collect({ argument: "{paused:x.stopped,active:x.started}" });
  expect(sites).toHaveLength(2);
  expect(sites[0]).toMatchObject({
    kind: "supply canRun.active",
    tree: "value x.started",
    frame: { index: 0 },
    policy: { name: "canRun", path: "/policy.tsx", type: "boolean" },
  });
  expect(sites[1]).toMatchObject({
    kind: "supply canRun.paused",
    tree: "value x.stopped",
    frame: { index: 1 },
  });
});
test("a later spread may replace a previously supplied value", () => {
  const sites = collect({ argument: "{active:false,...x}" });
  expect(sites[0].tree).toEqual({
    test: "own enumerable active in spread 1 of x",
    yes: "read active from spread 1 of x",
    no: false,
  });
  expect(sites[1].tree).toEqual({
    test: "own enumerable paused in spread 1 of x",
    yes: "read paused from spread 1 of x",
    no: "inherited paused",
  });
  expect(collect({ argument: "{...x,active:true}" })[0].tree).toBe(true);
});
test("a nonliteral argument retains its ordered property observations", () => {
  expect(collect({ argument: "x" })[1].tree).toBe("read paused at 1 of x");
});
test("omitted or computed inputs cannot masquerade as named fields", () => {
  expect(() => {
    collect({ argument: "{active:true}" });
  }).toThrow("Missing policy input paused");
  expect(() => {
    collect({ argument: "{[x.key]:true,paused:true}" });
  }).toThrow("Dynamic policy field");
});
