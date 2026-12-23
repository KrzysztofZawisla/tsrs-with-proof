import ts from "typescript";

type Control = { label: string; expressions: readonly ts.Node[] };

const logicalOperators = new Set([
  ts.SyntaxKind.AmpersandAmpersandToken,
  ts.SyntaxKind.BarBarToken,
  ts.SyntaxKind.QuestionQuestionToken,
  ts.SyntaxKind.AmpersandAmpersandEqualsToken,
  ts.SyntaxKind.BarBarEqualsToken,
  ts.SyntaxKind.QuestionQuestionEqualsToken,
]);

// Preserve the tested expression, including the operator that decides whether
// JavaScript evaluates another operand. Switch case order is significant.
const getControlExpressions = (node: ts.Node): Control | undefined => {
  const label = ts.SyntaxKind[node.kind];
  if (
    ts.isIfStatement(node) ||
    ts.isDoStatement(node) ||
    ts.isWhileStatement(node)
  ) {
    return { label, expressions: [node.expression] };
  }
  if (ts.isConditionalExpression(node)) {
    return { label, expressions: [node.condition] };
  }
  if (ts.isForStatement(node)) {
    return {
      label,
      expressions: [node.initializer, node.condition, node.incrementor].filter(
        (value): value is ts.Expression | ts.VariableDeclarationList => {
          return value !== undefined;
        },
      ),
    };
  }
  if (ts.isCatchClause(node)) {
    return {
      label,
      expressions: node.variableDeclaration ? [node.variableDeclaration] : [],
    };
  }
  if (ts.isSwitchStatement(node)) {
    return {
      label,
      expressions: [
        node.expression,
        ...node.caseBlock.clauses.map((clause) => {
          return ts.isCaseClause(clause)
            ? clause.expression
            : (clause.getFirstToken() ?? clause);
        }),
      ],
    };
  }
  if (
    ts.isBinaryExpression(node) &&
    logicalOperators.has(node.operatorToken.kind)
  ) {
    return {
      label: ts.SyntaxKind[node.operatorToken.kind],
      expressions: [node.left, node.right],
    };
  }
  if (
    ts.isOptionalChain(node) &&
    "questionDotToken" in node &&
    node.questionDotToken
  ) {
    return { label: "Optional" + label, expressions: [node] };
  }
  if (ts.isForInStatement(node) || ts.isForOfStatement(node)) {
    return { label, expressions: [node.expression] };
  }
  return undefined;
};
export default getControlExpressions;
