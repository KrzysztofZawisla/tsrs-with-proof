import { expect, test } from "vite-plus/test";
import ts from "typescript";
import countContractClauses from "../src/count-contract-clauses";

const count = (text: string): number => {
  const path = "demo.tsx";
  return countContractClauses({
    source: ts.createSourceFile(path, text, ts.ScriptTarget.ESNext, true),
    path,
  });
};
test("distinguishes directives from literal examples", () => {
  expect(count('const a="// @trusted";\nconst b=`\n// @assume false\n`;')).toBe(
    0,
  );
  expect(count("// @ensures result\r\n// @total\r\nconst ok=true;")).toBe(2);
  expect(count("const value=123;\n// @total")).toBe(1);
});
test.each([
  "/* @trusted */",
  "/**\n * @assume false\n */",
  "const x=true; // @ensures result",
  "// @requires true // @assume ok",
  "// @assert false",
])("refuses unsupported annotation %s", (text) => {
  expect(() => {
    return count(text);
  }).toThrow("demo.tsx(");
});
