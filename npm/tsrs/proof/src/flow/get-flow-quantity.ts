import ts from "typescript";
import type { Quantity } from "./flow.types";
import type { GetFlowQuantityArguments } from "./get-flow-quantity.types";

// A template concatenates already converted text. The lengths here are
// UTF-16 code units after JS conversion, not the length of the raw input.
const getFlowQuantity = ({
  expression,
  describeNode,
}: GetFlowQuantityArguments): { kind: string; tree: Quantity } | undefined => {
  if (ts.isTemplateExpression(expression)) {
    let constant = expression.head.text.length;
    const terms: string[] = [];
    for (const span of expression.templateSpans) {
      constant += span.literal.text.length;
      terms.push(
        "+length after conversion " +
          (terms.length + 1) +
          " " +
          describeNode(span.expression),
      );
    }
    return { kind: "template length", tree: { constant, terms } };
  }
  if (!ts.isBinaryExpression(expression)) {
    return undefined;
  }
  const { operatorToken, left, right } = expression;
  if (
    operatorToken.kind !== ts.SyntaxKind.MinusToken &&
    operatorToken.kind !== ts.SyntaxKind.PlusToken
  ) {
    return undefined;
  }
  const textual = (part: ts.Expression): boolean => {
    if (
      ts.isParenthesizedExpression(part) ||
      ts.isAsExpression(part) ||
      ts.isNonNullExpression(part) ||
      ts.isSatisfiesExpression(part)
    ) {
      return textual(part.expression);
    }
    if (
      ts.isBinaryExpression(part) &&
      part.operatorToken.kind === ts.SyntaxKind.PlusToken
    ) {
      return textual(part.left) || textual(part.right);
    }
    return (
      ts.isStringLiteralLike(part) ||
      ts.isTemplateExpression(part) ||
      ts.isTypeOfExpression(part)
    );
  };
  if (textual(left) || textual(right)) {
    return undefined;
  }
  // This additional integer theorem applies only to safe integer operands
  // whose mathematical result is safe. It never gives '+' string semantics.
  const subtract = operatorToken.kind === ts.SyntaxKind.MinusToken;
  const numeric = (part: ts.Expression): part is ts.NumericLiteral => {
    return ts.isNumericLiteral(part) && Number.isSafeInteger(Number(part.text));
  };
  const coefficient = subtract ? -1 : 1;
  const terms: string[] = [];
  let constant = 0;
  if (numeric(left)) {
    constant = Number(left.text);
  } else {
    terms.push("+left " + describeNode(left));
  }
  if (numeric(right)) {
    constant += coefficient * Number(right.text);
  } else {
    const sign = subtract ? "-" : "+";
    terms.push(sign + "right " + describeNode(right));
  }
  if (!Number.isSafeInteger(constant)) {
    return undefined;
  }
  return { kind: "safe integer result", tree: { constant, terms } };
};
export default getFlowQuantity;
