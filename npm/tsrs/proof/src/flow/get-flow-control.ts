import ts from "typescript";
import createFlowSelector from "./create-flow-selector";
import type { Selection } from "./flow.types";
import type { GetFlowControlArguments } from "./get-flow-control.types";

// Describe the next action at a local control boundary. The remainder of
// each arm has its own program points, including loop back edges.
const getFlowControl = ({
  node,
  point,
  describeNode,
}: GetFlowControlArguments): Selection | undefined => {
  const { select } = createFlowSelector({ describeNode });
  const action = (statement?: ts.Statement): string => {
    if (!statement) {
      return "fall through";
    }
    if (ts.isBlock(statement)) {
      return action(statement.statements[0]);
    }
    if (ts.isIfStatement(statement)) {
      return "test " + describeNode(statement.expression);
    }
    if (
      ts.isIterationStatement(statement, false) ||
      ts.isTryStatement(statement) ||
      ts.isSwitchStatement(statement)
    ) {
      return "enter " + point(statement);
    }
    if (ts.isReturnStatement(statement)) {
      return (
        "return " +
        (statement.expression ? describeNode(statement.expression) : "void")
      );
    }
    if (ts.isThrowStatement(statement)) {
      return "throw " + describeNode(statement.expression);
    }
    return "execute " + describeNode(statement);
  };
  const expressionControl = (node: ts.Node): Selection | undefined => {
    if (ts.isBinaryExpression(node)) {
      const { left, right, operatorToken } = node;
      const evaluate = "evaluate " + describeNode(right);
      const keep = "retain " + describeNode(left);
      switch (operatorToken.kind) {
        case ts.SyntaxKind.AmpersandAmpersandToken:
        case ts.SyntaxKind.AmpersandAmpersandEqualsToken:
          return select({ expression: left, yes: evaluate, no: keep });
        case ts.SyntaxKind.BarBarToken:
        case ts.SyntaxKind.BarBarEqualsToken:
          return select({ expression: left, yes: keep, no: evaluate });
        case ts.SyntaxKind.QuestionQuestionToken:
        case ts.SyntaxKind.QuestionQuestionEqualsToken:
          return {
            test: "nullish " + describeNode(left),
            yes: evaluate,
            no: keep,
          };
      }
    }
    if (
      (ts.isParameter(node) || ts.isBindingElement(node)) &&
      node.initializer
    ) {
      return {
        test: "undefined " + describeNode(node.name),
        yes: "evaluate " + describeNode(node.initializer),
        no: "keep supplied " + describeNode(node.name),
      };
    }
    if (
      (ts.isPropertyAccessExpression(node) ||
        ts.isElementAccessExpression(node) ||
        ts.isCallExpression(node)) &&
      node.questionDotToken
    ) {
      return {
        test: "nullish " + describeNode(node.expression),
        yes: "short circuit",
        no: "evaluate " + describeNode(node),
      };
    }
    return undefined;
  };
  if (ts.isIfStatement(node)) {
    return select({
      expression: node.expression,
      yes: action(node.thenStatement),
      no: action(node.elseStatement),
    });
  }
  if (
    ts.isWhileStatement(node) ||
    ts.isDoStatement(node) ||
    ts.isForStatement(node)
  ) {
    const condition = ts.isForStatement(node)
      ? node.condition
      : node.expression;
    const enter = "iterate " + action(node.statement);
    return condition
      ? select({ expression: condition, yes: enter, no: "exit loop" })
      : enter;
  }
  if (ts.isForOfStatement(node) || ts.isForInStatement(node)) {
    const next =
      ts.isForOfStatement(node) && node.awaitModifier ? "async next" : "next";
    const operation = ts.isForInStatement(node) ? "enumerate" : next;
    return {
      test: operation + " has item " + describeNode(node.expression),
      yes:
        "bind " +
        describeNode(node.initializer) +
        " then " +
        action(node.statement),
      no: "exit loop",
    };
  }
  if (ts.isCaseClause(node)) {
    const discriminant = node.parent.parent.expression;
    return {
      test:
        "strict " +
        describeNode(discriminant) +
        " === " +
        describeNode(node.expression),
      yes: "enter " + action(node.statements[0]),
      no: "search remaining cases",
    };
  }
  if (ts.isConditionalExpression(node)) {
    return select({
      expression: node.condition,
      yes: "evaluate " + describeNode(node.whenTrue),
      no: "evaluate " + describeNode(node.whenFalse),
    });
  }
  return expressionControl(node);
};
export default getFlowControl;
