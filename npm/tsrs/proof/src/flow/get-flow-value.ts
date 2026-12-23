import ts from "typescript";
import createFlowSelector from "./create-flow-selector";
import type { Selection } from "./flow.types";
import isBooleanExpression from "./is-boolean-expression";
import type { GetFlowValueArguments } from "./get-flow-value.types";

const getFlowValue = ({
  expression,
  describeNode,
  selector,
}: GetFlowValueArguments): Selection => {
  const { select, observe, atom } =
    selector ?? createFlowSelector({ describeNode });
  const lower = ({
    node,
    depth,
  }: {
    node: ts.Expression;
    depth: number;
  }): Selection => {
    if (
      ts.isAsExpression(node) ||
      ts.isNonNullExpression(node) ||
      ts.isTypeAssertionExpression(node) ||
      ts.isSatisfiesExpression(node) ||
      ts.isParenthesizedExpression(node)
    ) {
      return lower({ node: node.expression, depth });
    }
    if (node.kind === ts.SyntaxKind.TrueKeyword) {
      return true;
    }
    if (node.kind === ts.SyntaxKind.FalseKeyword) {
      return false;
    }
    if (
      ts.isPrefixUnaryExpression(node) &&
      node.operator === ts.SyntaxKind.ExclamationToken
    ) {
      return select({ expression: node.operand, yes: false, no: true });
    }
    if (ts.isStringLiteralLike(node)) {
      return { literal: node.text };
    }
    if (ts.isNumericLiteral(node) && Number.isSafeInteger(Number(node.text))) {
      return { constant: Number(node.text), terms: [] };
    }
    // Nested choices also get their own obligations. Stop inlining before
    // a deeply nested expression can expand the path set exponentially.
    if (depth < 2 && ts.isConditionalExpression(node)) {
      return select({
        expression: node.condition,
        yes: lower({ node: node.whenTrue, depth: depth + 1 }),
        no: lower({ node: node.whenFalse, depth: depth + 1 }),
      });
    }
    return operation({ node, depth });
  };
  const origin = (node: ts.Expression): string => {
    if (ts.isJsxElement(node)) {
      return "JSX root " + describeNode(node.openingElement);
    }
    if (ts.isJsxFragment(node)) {
      return "JSX fragment " + describeNode(node);
    }
    if (ts.isAwaitExpression(node)) {
      return "fulfilled " + describeNode(node.expression);
    }
    return "value " + describeNode(node);
  };
  const operation = ({
    node,
    depth,
  }: {
    node: ts.Expression;
    depth: number;
  }): Selection => {
    if (isBooleanExpression({ node })) {
      return select({ expression: node, yes: true, no: false });
    }
    if (!ts.isBinaryExpression(node) || depth >= 2) {
      return origin(node);
    }
    const { operatorToken, left, right } = node;
    const nullish = operatorToken.kind === ts.SyntaxKind.QuestionQuestionToken;
    const and = operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken;
    if (!nullish && !and && operatorToken.kind !== ts.SyntaxKind.BarBarToken) {
      return origin(node);
    }
    const value = "value " + describeNode(left);
    const fallback = lower({ node: right, depth: depth + 1 });
    if (nullish) {
      return {
        test: observe("nullish " + describeNode(left)),
        yes: fallback,
        no: value,
      };
    }
    const keep = isBooleanExpression({ node: left }) ? !and : value;
    return atom({
      expression: left,
      yes: and ? fallback : keep,
      no: and ? keep : fallback,
    });
  };
  return lower({ node: expression, depth: 0 });
};
export default getFlowValue;
