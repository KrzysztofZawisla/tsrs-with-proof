import { expect, test } from "vite-plus/test";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import loadFunctionContracts from "../../src/flow/load-function-contracts";
const read = ({ pages }: { pages: string[] }) => {
  const directory = mkdtempSync(join(tmpdir(), "function-contracts-"));
  try {
    for (const [index, text] of pages.entries()) {
      writeFileSync(join(directory, index + ".json"), text);
    }
    return loadFunctionContracts({ directory });
  } finally {
    rmSync(directory, { recursive: true, force: true });
  }
};
const page =
  '{"version":1,"modules":{"service.tsx":{"dispatch#1":[["return via return",1,[true]]]}}}';
test("reads a versioned set of function contracts", () => {
  expect(read({ pages: [page] })).toEqual({
    "service.tsx": { "dispatch#1": [["return via return", 1, [true]]] },
  });
});
test("rejects a module split across two pages", () => {
  expect(() => {
    read({ pages: [page, page] });
  }).toThrow("Repeated function module service.tsx");
});
test("escaped duplicate names cannot overwrite an accepted function", () => {
  const duplicate =
    '{"version":1,"modules":{"service.tsx":{"name":[],"n\\u0061me":[]}}}';
  expect(() => {
    read({ pages: [duplicate] });
  }).toThrow("Repeated contract key name");
});
test.each([
  "{}",
  "null",
  '{"version":2,"modules":{"a":{}}}',
  '{"version":1,"modules":{}}',
])("rejects incomplete or unknown formats %s", (text) => {
  expect(() => {
    read({ pages: [text] });
  }).toThrow("Invalid function contract file");
});
