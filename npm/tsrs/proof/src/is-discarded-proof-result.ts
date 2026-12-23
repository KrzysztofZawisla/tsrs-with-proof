import ts from "typescript";
import type { IsDiscardedProofResultArguments } from "./is-discarded-proof-result.types";

// Follow value-preserving wrappers and local variable aliases by binding.
// A non-local use, export or condition is a consumption boundary. This is
// deliberately a structural check, without claims about path feasibility.
const isDiscardedProofResult = ({
  call,
  checker,
}: IsDiscardedProofResultArguments): boolean => {
  const pending: ts.Node[] = [call];
  const expanded = new Set<ts.Symbol>();
  const readBinding = (node: ts.Identifier): ts.Symbol | undefined => {
    const owner = node.parent;
    if (ts.isVariableDeclaration(owner) && owner.name === node) {
      return undefined;
    }
    if (
      ts.isBinaryExpression(owner) &&
      owner.left === node &&
      owner.operatorToken.kind === ts.SyntaxKind.EqualsToken
    ) {
      return undefined;
    }
    if (ts.isShorthandPropertyAssignment(owner)) {
      return checker.getShorthandAssignmentValueSymbol(owner);
    }
    if (ts.isExportSpecifier(owner)) {
      if (owner.isTypeOnly || owner.parent.parent.isTypeOnly) {
        return undefined;
      }
      return checker.getExportSpecifierLocalTargetSymbol(owner);
    }
    return checker.getSymbolAtLocation(node);
  };
  const followLocal = (name: ts.Identifier): boolean => {
    const symbol = checker.getSymbolAtLocation(name);
    const declaration = symbol?.valueDeclaration;
    if (
      !symbol ||
      !declaration ||
      !ts.isVariableDeclaration(declaration) ||
      declaration.getSourceFile() !== call.getSourceFile() ||
      ts.getCombinedModifierFlags(declaration) & ts.ModifierFlags.Export
    ) {
      return false;
    }
    if (expanded.has(symbol)) {
      return true;
    }
    expanded.add(symbol);
    const scan = (node: ts.Node): void => {
      if (ts.isTypeNode(node)) {
        return;
      }
      if (
        ts.isIdentifier(node) &&
        node.text === name.text &&
        readBinding(node) === symbol
      ) {
        pending.push(node);
      }
      ts.forEachChild(node, scan);
    };
    scan(call.getSourceFile());
    return true;
  };
  const forwards = (value: ts.Node): boolean => {
    const parent = value.parent;
    if (ts.isBinaryExpression(parent)) {
      if (
        parent.operatorToken.kind === ts.SyntaxKind.EqualsEqualsEqualsToken ||
        parent.operatorToken.kind === ts.SyntaxKind.ExclamationEqualsEqualsToken
      ) {
        return true;
      }
      return (
        parent.right === value &&
        (parent.operatorToken.kind === ts.SyntaxKind.CommaToken ||
          parent.operatorToken.kind === ts.SyntaxKind.BarBarToken ||
          parent.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken ||
          parent.operatorToken.kind === ts.SyntaxKind.QuestionQuestionToken)
      );
    }
    return (
      ts.isParenthesizedExpression(parent) ||
      ts.isAsExpression(parent) ||
      ts.isNonNullExpression(parent) ||
      ts.isSatisfiesExpression(parent) ||
      ts.isTypeAssertionExpression(parent) ||
      ts.isAwaitExpression(parent) ||
      ts.isTypeOfExpression(parent) ||
      ts.isPrefixUnaryExpression(parent) ||
      (ts.isConditionalExpression(parent) && parent.condition !== value)
    );
  };
  const isUnused = (value: ts.Node): boolean => {
    const owner = value.parent;
    return (
      ts.isExpressionStatement(owner) ||
      ts.isVoidExpression(owner) ||
      (ts.isBinaryExpression(owner) &&
        owner.operatorToken.kind === ts.SyntaxKind.CommaToken &&
        owner.left === value) ||
      (ts.isForStatement(owner) &&
        (Object.is(owner.incrementor, value) ||
          Object.is(owner.initializer, value)))
    );
  };
  const followValue = (expression: ts.Node): boolean => {
    let value = expression;
    while (forwards(value)) {
      value = value.parent;
    }
    if (isUnused(value)) {
      return true;
    }
    const owner = value.parent;
    if (
      ts.isVariableDeclaration(owner) &&
      ts.isIdentifier(owner.name) &&
      Object.is(owner.initializer, value)
    ) {
      return followLocal(owner.name);
    }
    if (
      ts.isBinaryExpression(owner) &&
      owner.operatorToken.kind === ts.SyntaxKind.EqualsToken &&
      owner.right === value &&
      ts.isIdentifier(owner.left)
    ) {
      // An assignment both writes the binding and yields the assigned value.
      pending.push(owner);
      return followLocal(owner.left);
    }
    return false;
  };
  while (pending.length) {
    const value = pending.pop();
    if (value && !followValue(value)) {
      return false;
    }
  }
  return true;
};
export default isDiscardedProofResult;
