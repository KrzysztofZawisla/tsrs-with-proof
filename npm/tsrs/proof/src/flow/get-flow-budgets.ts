import ts from "typescript";
import type { FlowSite, Quantity } from "./flow.types";
import type { GetFlowBudgetsArguments } from "./get-flow-budgets.types";

// Upper bound on *explicit expression sites* per activation or loop round.
// A loop round includes evaluating the test, even when it fails. Count both
// arms of a choice, but never charge a nested function to its creator.
const getFlowBudgets = ({
  owner,
  source,
}: GetFlowBudgetsArguments): FlowSite[] => {
  const sites: FlowSite[] = [];
  const region = (node: ts.Node): Quantity => {
    const tree: Quantity = { constant: 0, terms: [] };
    sites.push({
      kind: node === owner ? "direct actions" : "loop actions",
      line:
        source.getLineAndCharacterOfPosition(node.getStart(source)).line + 1,
      tree,
    });
    return tree;
  };
  const action = (node: ts.Node): string | undefined => {
    if (
      ts.isNewExpression(node) ||
      ts.isCallExpression(node) ||
      ts.isTaggedTemplateExpression(node)
    ) {
      return "+call";
    }
    if (ts.isThrowStatement(node)) {
      return "+throw";
    }
    if (ts.isAwaitExpression(node) || ts.isYieldExpression(node)) {
      return "+suspend";
    }
    if (ts.isDeleteExpression(node)) {
      return "+write";
    }
    if (
      ts.isBinaryExpression(node) &&
      node.operatorToken.kind >= ts.SyntaxKind.FirstAssignment &&
      node.operatorToken.kind <= ts.SyntaxKind.LastAssignment
    ) {
      return "+write";
    }
    if (
      (ts.isPrefixUnaryExpression(node) || ts.isPostfixUnaryExpression(node)) &&
      (node.operator === ts.SyntaxKind.PlusPlusToken ||
        node.operator === ts.SyntaxKind.MinusMinusToken)
    ) {
      return "+write";
    }
    return undefined;
  };
  const visit = ({
    node,
    budget,
  }: {
    node: ts.Node;
    budget: Quantity;
  }): void => {
    if (ts.isTypeNode(node)) {
      return;
    }
    if (ts.isFunctionLike(node)) {
      // A computed method name executes in the enclosing expression.
      if (node.name && ts.isComputedPropertyName(node.name)) {
        visit({ node: node.name.expression, budget });
      }
      return;
    }
    const current = ts.isIterationStatement(node, false)
      ? region(node)
      : budget;
    const term = action(node);
    if (term) {
      current.terms.push(term);
    }
    ts.forEachChild(node, (child) => {
      visit({ node: child, budget: current });
    });
  };
  const budget = region(owner);
  for (const parameter of owner.parameters) {
    visit({ node: parameter, budget });
  }
  visit({ node: owner.body, budget });
  return sites;
};
export default getFlowBudgets;
