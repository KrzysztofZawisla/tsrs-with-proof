import ts from "typescript";
import type { FlowSite, Selection } from "./flow.types";
import getFlowBindings from "./get-flow-bindings";
import getFlowBudgets from "./get-flow-budgets";
import getFlowControl from "./get-flow-control";
import getFlowDestination from "./get-flow-destination";
import getFlowEffect from "./get-flow-effect";
import getFlowOutcome from "./get-flow-outcome";
import getFlowQuantity from "./get-flow-quantity";
import getFlowSlots from "./get-flow-slots";
import getFlowTraces from "./get-flow-traces";
import getFlowValue from "./get-flow-value";
import getPolicyInputs from "./get-policy-inputs";
import type { ProjectFunctionFlowArguments } from "./project-function-flow.types";

const projectFunctionFlow = ({
  owner,
  describeNode,
  source,
  resolvePolicy,
}: ProjectFunctionFlowArguments): FlowSite[] => {
  const sites: FlowSite[] = [];
  const points = new Map<ts.Node, string>();
  const point = (node: ts.Node): string => {
    let key = points.get(node);
    if (!key) {
      key = ts.SyntaxKind[node.kind] + " " + (points.size + 1);
      points.set(node, key);
    }
    return key;
  };
  const completion = ({
    node,
    emit,
  }: {
    node: ts.Node;
    emit: (site: { kind: string; tree: Selection }) => void;
  }): void => {
    if (
      ts.isReturnStatement(node) ||
      ts.isThrowStatement(node) ||
      (node === owner.body && ts.isExpression(node))
    ) {
      const kind = ts.isThrowStatement(node) ? "throw" : "return";
      const expression =
        ts.isReturnStatement(node) || ts.isThrowStatement(node)
          ? node.expression
          : node;
      const route = getFlowDestination({ node, owner, point, kind });
      emit({
        kind: kind + " via " + route,
        tree: expression
          ? getFlowValue({ expression, describeNode })
          : "undefined",
      });
      if (expression) {
        const quantity = getFlowQuantity({ expression, describeNode });
        if (quantity) {
          emit(quantity);
        }
      }
    }
  };
  const visit = (node: ts.Node): void => {
    if (ts.isTypeNode(node) || (ts.isFunctionLike(node) && node !== owner)) {
      return;
    }
    const emit = ({ kind, tree }: { kind: string; tree: Selection }): void => {
      const line =
        source.getLineAndCharacterOfPosition(node.getStart(source)).line + 1;
      sites.push({ kind, line, tree });
    };
    if (
      ts.isTryStatement(node) ||
      ts.isSwitchStatement(node) ||
      ts.isIterationStatement(node, false)
    ) {
      point(node);
    }
    completion({ node, emit });
    if (ts.isCallExpression(node)) {
      const policy = resolvePolicy?.(node);
      if (policy) {
        sites.push(
          ...getPolicyInputs({ call: node, policy, describeNode, source }),
        );
      }
    }
    sites.push(...getFlowSlots({ node, describeNode, source }));
    const control = getFlowControl({ node, point, describeNode });
    if (control !== undefined) {
      emit({ kind: "select " + ts.SyntaxKind[node.kind], tree: control });
    }
    const effect = getFlowEffect({ node, owner, point, describeNode });
    if (effect !== undefined) {
      emit({ kind: "effect " + ts.SyntaxKind[node.kind], tree: effect });
    }
    ts.forEachChild(node, visit);
  };
  for (const parameter of owner.parameters) {
    visit(parameter);
  }
  visit(owner.body);
  if (!sites.length) {
    // The empty rejection handler is deliberately a recovery, not a rethrow.
    if (!ts.isBlock(owner.body) || owner.body.statements.length) {
      throw new Error(
        "Missing observable transfer at " +
          source.fileName +
          "(" +
          owner.getStart(source) +
          ")",
      );
    }
    sites.push({
      kind: "empty body",
      line:
        source.getLineAndCharacterOfPosition(owner.body.getStart(source)).line +
        1,
      tree: "undefined",
    });
  }
  const completionSite = getFlowOutcome({ owner, source, describeNode });
  if (completionSite) {
    sites.push(completionSite);
  }
  return [
    ...getFlowBudgets({ owner, source }),
    ...getFlowBindings({ owner, source, describeNode }),
    ...sites,
    ...getFlowTraces({ owner, describeNode, source }),
  ];
};
export default projectFunctionFlow;
