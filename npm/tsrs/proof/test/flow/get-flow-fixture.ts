import ts from "typescript";
import createFlowRenderer from "../../src/flow/create-flow-renderer";
import describeFlowContract from "../../src/flow/describe-flow-contract";
import type { FlowSite, FunctionFlow, Rule } from "../../src/flow/flow.types";
import projectFunctionFlow from "../../src/flow/project-function-flow";
import type { GetFlowFixtureArguments } from "./get-flow-fixture.types";
const getFlowFixture = ({ code }: GetFlowFixtureArguments) => {
  const path = "src/example.tsx";
  const source = ts.createSourceFile(
    path,
    "const example = " + code + ";",
    ts.ScriptTarget.Latest,
    true,
  );
  const statement = source.statements[0];
  if (!ts.isVariableStatement(statement)) {
    throw new Error("Missing binding");
  }
  const owner = statement.declarationList.declarations[0].initializer;
  if (!owner || !ts.isArrowFunction(owner)) {
    throw new Error("Expected an arrow");
  }
  const { describeNode } = createFlowRenderer({ source, names: new Map() });
  const sites = projectFunctionFlow({ owner, describeNode, source });
  const flow: FunctionFlow = {
    path,
    id: "example#1",
    line: 1,
    column: 17,
    depth: 0,
    sites,
  };
  const get = (kind: string): FlowSite => {
    const found = sites.find((site) => {
      return site.kind === kind;
    });
    if (!found) {
      throw new Error("Missing " + kind);
    }
    return found;
  };
  const describe = (kind: string): Rule => {
    const [, ...cases] = describeFlowContract({ site: get(kind) });
    return [kind, 1, ...cases];
  };
  return { owner, source, flow, get, describe, describeNode };
};
export default getFlowFixture;
