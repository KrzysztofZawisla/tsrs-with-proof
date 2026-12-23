import ts from "typescript";
import type { FlowSite, Quantity, Selection } from "./flow.types";
import type { GetFlowTracesArguments } from "./get-flow-traces.types";

// A region ends at an explicit exit, a control boundary or the end of
// the block. Each position carries an independent, arbitrary event cost.
// Equality for every cost therefore distinguishes omissions, duplicates
// and reordering. No bound on loop iterations is used.
const getFlowTraces = ({
  owner,
  describeNode,
  source,
}: GetFlowTracesArguments): FlowSite[] => {
  const sites: FlowSite[] = [];
  const label = (expression: ts.Expression): string => {
    if (
      ts.isParenthesizedExpression(expression) ||
      ts.isAsExpression(expression) ||
      ts.isSatisfiesExpression(expression) ||
      ts.isNonNullExpression(expression)
    ) {
      return label(expression.expression);
    }
    if (ts.isAwaitExpression(expression)) {
      return "await " + label(expression.expression);
    }
    if (ts.isCallExpression(expression)) {
      return "call " + describeNode(expression.expression);
    }
    if (ts.isNewExpression(expression)) {
      return "construct " + describeNode(expression.expression);
    }
    if (
      ts.isBinaryExpression(expression) &&
      expression.operatorToken.kind >= ts.SyntaxKind.FirstAssignment &&
      expression.operatorToken.kind <= ts.SyntaxKind.LastAssignment
    ) {
      return (
        describeNode(expression.left) +
        " " +
        expression.operatorToken.getText(source) +
        " " +
        label(expression.right)
      );
    }
    if (ts.isFunctionLike(expression)) {
      return "closure";
    }
    if (ts.isObjectLiteralExpression(expression)) {
      return "record";
    }
    if (ts.isArrayLiteralExpression(expression)) {
      return "array";
    }
    return describeNode(expression);
  };
  const stage = (node: ts.Statement): string => {
    if (ts.isReturnStatement(node)) {
      return node.expression ? "return " + label(node.expression) : "return";
    }
    if (ts.isThrowStatement(node)) {
      return "throw " + label(node.expression);
    }
    if (ts.isExpressionStatement(node)) {
      return label(node.expression);
    }
    if (ts.isVariableStatement(node)) {
      return (
        "bind " +
        node.declarationList.declarations
          .map(({ name, initializer }) => {
            return (
              describeNode(name) +
              (initializer ? " from " + label(initializer) : "")
            );
          })
          .join(", ")
      );
    }
    if (ts.isIfStatement(node)) {
      return "test " + describeNode(node.expression);
    }
    return ts.SyntaxKind[node.kind];
  };
  const cost = (actions: string[]): Quantity => {
    return {
      constant: 0,
      terms: [...actions.entries()].map(([index, action]) => {
        return "+" + (index + 1) + " " + action;
      }),
    };
  };
  const terminal = (node: ts.Statement): boolean => {
    return (
      ts.isBreakStatement(node) ||
      ts.isContinueStatement(node) ||
      ts.isReturnStatement(node) ||
      ts.isThrowStatement(node)
    );
  };
  const boundary = (node: ts.Statement): boolean => {
    return (
      ts.isIfStatement(node) ||
      ts.isTryStatement(node) ||
      ts.isSwitchStatement(node) ||
      ts.isIterationStatement(node, false) ||
      ts.isBlock(node)
    );
  };
  const sequence = (statements: readonly ts.Statement[]): void => {
    const line = (node: ts.Node): number => {
      return (
        source.getLineAndCharacterOfPosition(node.getStart(source)).line + 1
      );
    };
    // A local branch includes the first statement following it if reached.
    // Crossing an inner loop, try or decision starts a separate obligation.
    const branch = ({
      arm,
      next,
    }: {
      arm?: ts.Statement;
      next?: ts.Statement;
    }): Quantity => {
      const single = arm ? [arm] : [];
      const steps = arm && ts.isBlock(arm) ? arm.statements : single;
      const actions: string[] = [];
      for (const item of steps) {
        actions.push(stage(item));
        if (terminal(item) || boundary(item) || actions.length === 3) {
          return cost(actions);
        }
      }
      if (next) {
        actions.push(stage(next));
      }
      return cost(actions);
    };
    let prefix: string[] = [];
    let start = 0;
    const flush = (): void => {
      if (prefix.length > 1) {
        sites.push({ line: start, kind: "sequence", tree: cost(prefix) });
      }
      prefix = [];
    };
    for (const [index, statement] of statements.entries()) {
      if (
        ts.isTypeAliasDeclaration(statement) ||
        ts.isInterfaceDeclaration(statement)
      ) {
        continue;
      }
      if (!prefix.length) {
        start = line(statement);
      }
      prefix.push(stage(statement));
      if (ts.isIfStatement(statement)) {
        const next = statements[index + 1];
        const tree: Selection = {
          test: "truth " + describeNode(statement.expression),
          yes: branch({ arm: statement.thenStatement, next }),
          no: branch({ arm: statement.elseStatement, next }),
        };
        sites.push({ line: line(statement), kind: "branch visits", tree });
      }
      if (terminal(statement) || boundary(statement) || prefix.length === 4) {
        flush();
      }
      if (terminal(statement)) {
        break;
      }
    }
    flush();
  };
  const visit = (node: ts.Node): void => {
    if (ts.isFunctionLike(node) || ts.isTypeNode(node)) {
      return;
    }
    if (ts.isBlock(node) || ts.isCaseClause(node) || ts.isDefaultClause(node)) {
      sequence(node.statements);
    }
    ts.forEachChild(node, visit);
  };
  visit(owner.body);
  return sites;
};
export default getFlowTraces;
