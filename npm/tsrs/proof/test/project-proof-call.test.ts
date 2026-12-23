import { expect, test } from "vite-plus/test";
import ts from "typescript";
import projectProofCall from "../src/project-proof-call";

const project = (body: string) => {
  const options: ts.CompilerOptions = { noLib: true, types: [] };
  const host = ts.createCompilerHost(options, true);
  const code =
    "const leaf=({a}:{a:number}):number=>{return a;};const guard=({a}:{a:number}):number=>{" +
    body +
    "};";
  const file = ts.createSourceFile(
    "sample.ts",
    code,
    ts.ScriptTarget.Latest,
    true,
  );
  host.getSourceFile = () => {
    return file;
  };
  const program = ts.createProgram(["sample.ts"], options, host);
  const checker = program.getTypeChecker();
  const statement = file.statements[1];
  if (!ts.isVariableStatement(statement)) {
    throw new Error("Missing guard");
  }
  const arrow = statement.declarationList.declarations[0].initializer;
  if (!arrow || !ts.isArrowFunction(arrow)) {
    throw new Error("Missing arrow");
  }
  const calls: ts.CallExpression[] = [];
  const visit = (node: ts.Node): void => {
    if (ts.isCallExpression(node)) {
      calls.push(node);
    }
    ts.forEachChild(node, visit);
  };
  visit(arrow);
  return projectProofCall({
    arrow,
    node: calls[0],
    checker,
    fields: new Map([["a", "number"]]),
    result: "number",
    path: file.fileName,
  });
};
test("preserves the position and identity of a directly forwarded scalar", () => {
  const value = project("if(a<1){return 0;}return leaf({a});");
  expect(value.replacement).toBe("leaf(a)");
  expect(value.call.target.name).toBe("leaf");
  expect(value.call.signature).toBe("(a: number): number");
});
test.each([
  "return leaf({a: a+1});",
  "return leaf({a: b});",
  "return leaf({...opts});",
  "return leaf(a);",
  "return leaf?.({a});",
  "return leaf({a},{a});",
  "return leaf({a})+1;",
  "if(a){return leaf({a});}return 0;",
  "return leaf({a}); return 0;",
  "return holder.leaf({a});",
  "return leaf({get a(){return 1;}});",
  "return leaf({b});",
])("rejects unexpected projection in %s", (body) => {
  expect(() => {
    project(body);
  }).toThrow();
});
