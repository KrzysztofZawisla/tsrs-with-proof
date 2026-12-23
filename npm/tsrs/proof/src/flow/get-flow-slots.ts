import ts from "typescript";
import type { FlowSite, Frame } from "./flow.types";
import getFlowValue from "./get-flow-value";
import type { GetFlowSlotsArguments } from "./get-flow-slots.types";

// Observe data at the hand-off. A call may have evaluated its arguments
// without executing the callee. Do not spread an arbitrary JS iterator or
// turn a dynamic property name into a fixed field.
const getFlowSlots = ({
  node,
  describeNode,
  source,
}: GetFlowSlotsArguments): FlowSite[] => {
  const sites: FlowSite[] = [];
  const line = (item: ts.Node): number => {
    return source.getLineAndCharacterOfPosition(item.getStart(source)).line + 1;
  };
  const tuple = ({
    items,
    recipient,
  }: {
    items: readonly ts.Expression[];
    recipient: string;
  }): void => {
    if (
      items.length > 8 ||
      items.some((item) => {
        return ts.isSpreadElement(item) || ts.isOmittedExpression(item);
      })
    ) {
      return;
    }
    const origins = items.map(describeNode);
    for (const [index, expression] of items.entries()) {
      sites.push({
        kind: recipient + " [" + index + "/" + items.length + "]",
        line: line(expression),
        tree: getFlowValue({ expression, describeNode }),
        frame: { shape: "tuple", origins, index },
      });
    }
  };
  const record = (
    item: ts.PropertyAssignment | ts.ShorthandPropertyAssignment,
  ): Frame | undefined => {
    const literal = item.parent;
    if (
      !ts.isObjectLiteralExpression(literal) ||
      literal.properties.length > 8
    ) {
      return undefined;
    }
    const origins: string[] = [];
    const keys = new Set<string>();
    for (const field of literal.properties) {
      if (
        !ts.isShorthandPropertyAssignment(field) &&
        !ts.isPropertyAssignment(field)
      ) {
        return undefined;
      }
      if (
        !ts.isIdentifier(field.name) ||
        field.name.text === "__proto__" ||
        keys.has(field.name.text)
      ) {
        return undefined;
      }
      keys.add(field.name.text);
      origins.push(
        describeNode(
          ts.isShorthandPropertyAssignment(field)
            ? field.name
            : field.initializer,
        ),
      );
    }
    return {
      shape: "record",
      origins,
      index: literal.properties.indexOf(item),
    };
  };
  if (ts.isArrayLiteralExpression(node)) {
    tuple({ items: node.elements, recipient: "array" });
  }
  if (
    (ts.isCallExpression(node) || ts.isNewExpression(node)) &&
    node.arguments
  ) {
    tuple({
      items: node.arguments,
      recipient: "argument to " + describeNode(node.expression),
    });
  }
  if (ts.isPropertyAssignment(node) || ts.isShorthandPropertyAssignment(node)) {
    const expression = ts.isPropertyAssignment(node)
      ? node.initializer
      : node.name;
    sites.push({
      kind: "initialize " + describeNode(node.name),
      line: line(node),
      tree: getFlowValue({ expression, describeNode }),
      frame: record(node),
    });
  }
  if (ts.isJsxAttribute(node) && node.initializer) {
    const { initializer } = node;
    const expression = ts.isJsxExpression(initializer)
      ? initializer.expression
      : initializer;
    if (
      expression &&
      (ts.isStringLiteral(initializer) || ts.isJsxExpression(initializer))
    ) {
      sites.push({
        kind: "JSX " + describeNode(node.name),
        line: line(node),
        tree: getFlowValue({ expression, describeNode }),
      });
    }
  }
  return sites;
};
export default getFlowSlots;
