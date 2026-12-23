import ts from "typescript";
import type { Selection } from "./flow.types";
import getFlowDestination from "./get-flow-destination";
import type { GetFlowEffectArguments } from "./get-flow-effect.types";

// Each expression site is considered when reached. It may signal failure
// even when all preceding calls with the same spelling succeeded.
const getFlowEffect = ({
  node,
  owner,
  point,
  describeNode,
}: GetFlowEffectArguments): Selection | undefined => {
  const failure = (): string => {
    return getFlowDestination({ node, owner, point, kind: "throw" });
  };
  if (ts.isAwaitExpression(node)) {
    const source = describeNode(node.expression);
    return {
      test: "fulfilled",
      yes: "resume with " + source,
      no: failure() + " rejection of " + source,
    };
  }
  if (ts.isBreakStatement(node) || ts.isContinueStatement(node)) {
    if (node.label) {
      throw new Error("Unmodelled labelled exit " + describeNode(node));
    }
    return getFlowDestination({
      node,
      owner,
      point,
      kind: ts.isBreakStatement(node) ? "break" : "continue",
    });
  }
  const write =
    ts.isBinaryExpression(node) &&
    node.operatorToken.kind >= ts.SyntaxKind.FirstAssignment &&
    node.operatorToken.kind <= ts.SyntaxKind.LastAssignment;
  const update =
    (ts.isPrefixUnaryExpression(node) || ts.isPostfixUnaryExpression(node)) &&
    (node.operator === ts.SyntaxKind.PlusPlusToken ||
      node.operator === ts.SyntaxKind.MinusMinusToken);
  if (
    !write &&
    !update &&
    !ts.isDeleteExpression(node) &&
    !ts.isCallExpression(node) &&
    !ts.isNewExpression(node) &&
    !ts.isTaggedTemplateExpression(node)
  ) {
    return undefined;
  }
  const source = describeNode(node);
  const parent = node.parent;
  const destination = (): string => {
    if (ts.isAwaitExpression(parent)) {
      return "await";
    }
    if (ts.isExpressionStatement(parent)) {
      return "discard";
    }
    if (ts.isReturnStatement(parent) || owner.body === node) {
      return getFlowDestination({ node, owner, point, kind: "return" });
    }
    if (ts.isThrowStatement(parent)) {
      return failure();
    }
    if (ts.isVariableDeclaration(parent)) {
      return "bind " + describeNode(parent.name);
    }
    if (ts.isPropertyAssignment(parent)) {
      return "initialize " + describeNode(parent.name);
    }
    if (ts.isCallExpression(parent) || ts.isNewExpression(parent)) {
      if (Object.is(parent.expression, node)) {
        return "callee";
      }
      const index = parent.arguments?.findIndex((argument) => {
        return argument === node;
      });
      return "operand " + index + " of " + describeNode(parent.expression);
    }
    return "use in " + ts.SyntaxKind[parent.kind];
  };
  return {
    test: "normal",
    yes: destination() + " value of " + source,
    no: failure() + " error of " + source,
  };
};
export default getFlowEffect;
