import ts from "typescript";
import type { Select, Selection } from "./flow.types";
import type { CreateFlowSelectorArguments } from "./create-flow-selector.types";

// An observation represents a specific evaluation. Repeated reads through
// accessors are allowed to disagree, including inside the same predicate.
const createFlowSelector = ({ describeNode }: CreateFlowSelectorArguments) => {
  const reads = new Map<string, number>();
  const observe = (label: string): string => {
    const count = (reads.get(label) ?? 0) + 1;
    reads.set(label, count);
    return count + " " + label;
  };
  const comparison = (
    expression: ts.BinaryExpression,
  ): { test: string; equal: boolean } | undefined => {
    const { operatorToken, left, right } = expression;
    const op = operatorToken.kind;
    const strict =
      op === ts.SyntaxKind.EqualsEqualsEqualsToken ||
      op === ts.SyntaxKind.ExclamationEqualsEqualsToken;
    const loose =
      op === ts.SyntaxKind.EqualsEqualsToken ||
      op === ts.SyntaxKind.ExclamationEqualsToken;
    if (!strict && !loose) {
      return undefined;
    }
    const equal =
      op === ts.SyntaxKind.EqualsEqualsEqualsToken ||
      op === ts.SyntaxKind.EqualsEqualsToken;
    if (strict && ts.isStringLiteralLike(right)) {
      const term = JSON.stringify([describeNode(left), right.text]);
      return { test: observe("text " + term), equal };
    }
    const test = strict
      ? "strict " + describeNode(left) + " === " + describeNode(right)
      : "loose " + describeNode(left) + " == " + describeNode(right);
    return { test: observe(test), equal };
  };
  const atom = ({ expression, yes, no }: Select): Selection => {
    if (
      ts.isParenthesizedExpression(expression) ||
      ts.isAsExpression(expression) ||
      ts.isTypeAssertionExpression(expression) ||
      ts.isNonNullExpression(expression) ||
      ts.isSatisfiesExpression(expression)
    ) {
      return atom({ expression: expression.expression, yes, no });
    }
    if (expression.kind === ts.SyntaxKind.TrueKeyword) {
      return yes;
    }
    if (
      expression.kind === ts.SyntaxKind.FalseKeyword ||
      expression.kind === ts.SyntaxKind.NullKeyword
    ) {
      return no;
    }
    if (
      ts.isPrefixUnaryExpression(expression) &&
      expression.operator === ts.SyntaxKind.ExclamationToken
    ) {
      return atom({ expression: expression.operand, yes: no, no: yes });
    }
    const match = ts.isBinaryExpression(expression) && comparison(expression);
    if (match) {
      const { test, equal } = match;
      return equal ? { test, yes, no } : { test, yes: no, no: yes };
    }
    return { test: observe("truth " + describeNode(expression)), yes, no };
  };
  const select = ({ expression, yes, no }: Select): Selection => {
    if (
      ts.isParenthesizedExpression(expression) ||
      ts.isAsExpression(expression) ||
      ts.isSatisfiesExpression(expression) ||
      ts.isNonNullExpression(expression) ||
      ts.isTypeAssertionExpression(expression)
    ) {
      return select({ expression: expression.expression, yes, no });
    }
    if (
      ts.isPrefixUnaryExpression(expression) &&
      expression.operator === ts.SyntaxKind.ExclamationToken
    ) {
      return select({ expression: expression.operand, yes: no, no: yes });
    }
    if (ts.isBinaryExpression(expression)) {
      const { left, right, operatorToken } = expression;
      switch (operatorToken.kind) {
        case ts.SyntaxKind.AmpersandAmpersandToken:
          return atom({
            expression: left,
            yes: atom({ expression: right, yes, no }),
            no,
          });
        case ts.SyntaxKind.BarBarToken:
          return atom({
            expression: left,
            yes,
            no: atom({ expression: right, yes, no }),
          });
        case ts.SyntaxKind.QuestionQuestionToken:
          return {
            test: observe("nullish " + describeNode(left)),
            yes: atom({ expression: right, yes, no }),
            no: atom({ expression: left, yes, no }),
          };
      }
    }
    if (ts.isConditionalExpression(expression)) {
      return atom({
        expression: expression.condition,
        yes: atom({ expression: expression.whenTrue, yes, no }),
        no: atom({ expression: expression.whenFalse, yes, no }),
      });
    }
    return atom({ expression, yes, no });
  };
  return { select, atom, observe };
};
export default createFlowSelector;
