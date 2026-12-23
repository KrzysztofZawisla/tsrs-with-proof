import { expect, test } from "vite-plus/test";
import ts from "typescript";
import isDiscardedProofResult from "../src/is-discarded-proof-result";
test.each([
  { body: "void (choose());", discarded: true },
  { body: "const a=choose();const alias=a;void alias;", discarded: true },
  { body: "const a=choose();const alias=a;export {alias};", discarded: false },
  { body: "if(choose()){action();}", discarded: false },
  { body: "let a; a=choose();", discarded: true },
  { body: "let a; a=choose(); void a;", discarded: true },
  { body: "let a; let b; b=a=choose(); void b;", discarded: true },
  { body: "let a; a=choose(); if(a){action()}", discarded: false },
  { body: "let a; use(a=choose());", discarded: false },
  { body: "export let a; a=choose();", discarded: false },
  { body: "store.enabled=choose();", discarded: false },
  { body: "choose()===true;", discarded: true },
  { body: "const a=true!==choose(); void a;", discarded: true },
  { body: "if(true===choose()) action();", discarded: false },
  { body: "const a=choose();const b=a;let z=b;z=a;void z;", discarded: true },
  { body: "let a; let b; a=choose(); b=a; a=b;", discarded: true },
  { body: "let a;let b;a=choose();b=a;a=b;consume(a);", discarded: false },
  { body: "const a=choose();export type {a};", discarded: true },
])("follows the binding in $body", ({ body, discarded }) => {
  const options = { noLib: true, types: [] };
  const host = ts.createCompilerHost(options, true);
  const source = ts.createSourceFile(
    "sample.ts",
    body,
    ts.ScriptTarget.Latest,
    true,
  );
  host.getSourceFile = () => {
    return source;
  };
  const program = ts.createProgram(["sample.ts"], options, host);
  const checker = program.getTypeChecker();
  const results: boolean[] = [];
  const visit = (node: ts.Node): void => {
    if (
      ts.isCallExpression(node) &&
      node.expression.getText(source) === "choose"
    ) {
      results.push(isDiscardedProofResult({ call: node, checker }));
    }
    ts.forEachChild(node, visit);
  };
  visit(source);
  expect(results).toEqual([discarded]);
});
