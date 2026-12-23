import ts from "typescript";
import type { FlowSite, Selection } from "./flow.types";
import getFlowValue from "./get-flow-value";
import type { GetPolicyInputsArguments } from "./get-policy-inputs.types";

// The scalar proof starts after the argument has been evaluated and its
// properties read. Prove what reaches each formal slot at this call site.
// A spread can replace an earlier field. An inherited value is unconstrained.
const getPolicyInputs = ({
  call,
  policy,
  describeNode,
  source,
}: GetPolicyInputsArguments): FlowSite[] => {
  const { name, path, replay } = policy;
  const [argument] = call.arguments;
  const line =
    source.getLineAndCharacterOfPosition(call.getStart(source)).line + 1;
  const fail = (reason: string): never => {
    throw new Error(
      source.fileName + "(" + line + ") " + name + " - " + reason,
    );
  };
  if (
    !argument ||
    call.arguments.length !== 1 ||
    ts.isSpreadElement(argument) ||
    call.questionDotToken
  ) {
    return fail("Expected one direct policy input");
  }
  const data = (
    field: ts.ObjectLiteralElementLike,
  ): { name: string; expression: ts.Expression } => {
    if (
      !ts.isPropertyAssignment(field) &&
      !ts.isShorthandPropertyAssignment(field)
    ) {
      return fail("Only data fields and spreads are projected");
    }
    const property = field.name;
    if (!ts.isIdentifier(property) && !ts.isStringLiteral(property)) {
      return fail("Dynamic policy field name");
    }
    if (property.text === "__proto__") {
      return fail("Unexpected policy prototype");
    }
    return {
      name: property.text,
      expression: ts.isPropertyAssignment(field) ? field.initializer : property,
    };
  };
  const fromRecord = ({
    key,
    fields,
  }: {
    key: string;
    fields: ts.ObjectLiteralExpression["properties"];
  }): Selection => {
    let value: Selection | undefined;
    for (const [index, field] of fields.entries()) {
      if (ts.isSpreadAssignment(field)) {
        const spread = describeNode(field.expression);
        const origin = "spread " + index + " of " + spread;
        value = {
          test: "own enumerable " + key + " in " + origin,
          yes: "read " + key + " from " + origin,
          no: value ?? "inherited " + key,
        };
        continue;
      }
      const entry = data(field);
      if (entry.name === key) {
        value = getFlowValue({ expression: entry.expression, describeNode });
      }
    }
    return value ?? fail("Missing policy input " + key);
  };
  const origins = replay.parameters.map(([key]) => {
    return name + "." + key;
  });
  const input = ({ key, index }: { key: string; index: number }): Selection => {
    if (!replay.namedArguments) {
      return getFlowValue({ expression: argument, describeNode });
    }
    if (ts.isObjectLiteralExpression(argument)) {
      return fromRecord({ key, fields: argument.properties });
    }
    return "read " + key + " at " + index + " of " + describeNode(argument);
  };
  return [...replay.parameters.entries()].map(([index, [key, type]]) => {
    return {
      line,
      kind: "supply " + name + "." + key,
      tree: input({ key, index }),
      frame: { shape: "record", origins, index },
      policy: { name, path, parameter: key, type, index },
    };
  });
};
export default getPolicyInputs;
