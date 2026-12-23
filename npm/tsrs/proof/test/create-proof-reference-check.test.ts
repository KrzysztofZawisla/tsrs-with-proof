import { expect, test } from "vite-plus/test";
import ts from "typescript";
import fixture from "./proof-workspace.fixture";
import createProofReferenceCheck from "../src/create-proof-reference-check";

test.each([
  { alias: "run", use: "accept(run);", allowed: false },
  { alias: "other", use: "const method={other};", allowed: false },
  {
    alias: "run",
    use: "const test=(run:number)=>{return run;};",
    allowed: true,
  },
  { alias: "go", use: "go({input:1});", allowed: true },
  { alias: "go", use: "const obj={go:false};consume(obj.go);", allowed: true },
])("checks references by binding in $use", ({ alias, use, allowed }) => {
  const { checker, files } = fixture({
    "/leaf.tsx": "const leaf=()=>0; export default leaf;",
    "/run.tsx": use + "import " + alias + ' from "./leaf";',
  });
  const [leaf, file] = files;
  const statement = leaf.source.statements[0];
  if (!ts.isVariableStatement(statement)) {
    throw new Error("Missing test binding");
  }
  const target = checker.getSymbolAtLocation(
    statement.declarationList.declarations[0].name,
  );
  if (!target) {
    throw new Error("Unbound test policy");
  }
  const inspect = createProofReferenceCheck({
    file,
    checker,
    guarded: new Map([[target, "leaf"]]),
    protectedSources: new Map([[leaf.source, "leaf"]]),
  });
  const visit = (node: ts.Node): void => {
    inspect(node);
    ts.forEachChild(node, visit);
  };
  const check = () => {
    visit(file.source);
  };
  if (allowed) {
    expect(check).not.toThrow();
  } else {
    expect(check).toThrow(/Indirect policy reference in .*run.*leaf/);
  }
});
