import ts from "typescript";
import type { CreateProofReferenceCheckArguments } from "./create-proof-reference-check.types";

// A projected call is checked against the callee's precondition. A reference
// passed to a callback or stored in an object has no such proof.
const createProofReferenceCheck = ({
  file,
  checker,
  guarded,
  protectedSources,
}: CreateProofReferenceCheckArguments): ((node: ts.Node) => void) => {
  const { source, path } = file;
  const names = new Set(guarded.values());
  const resolve = (symbol: ts.Symbol | undefined): ts.Symbol | undefined => {
    return symbol && symbol.flags & ts.SymbolFlags.Alias
      ? checker.getAliasedSymbol(symbol)
      : symbol;
  };
  const reject = ({ node, name }: { node: ts.Node; name: string }): never => {
    const line =
      source.getLineAndCharacterOfPosition(node.getStart(source)).line + 1;
    throw new Error(
      "Indirect policy reference in " +
        path +
        "(" +
        line +
        ") to " +
        name +
        ". Call its verified wrapper instead.",
    );
  };
  // Resolve local import spellings up front, even for references preceding an import.
  const include = (alias: ts.Identifier): void => {
    const target = resolve(checker.getSymbolAtLocation(alias));
    if (target && guarded.has(target)) {
      names.add(alias.text);
    }
  };
  for (const statement of source.statements) {
    if (!ts.isImportDeclaration(statement) || !statement.importClause) {
      continue;
    }
    const { name, namedBindings } = statement.importClause;
    if (name) {
      include(name);
    }
    if (namedBindings && ts.isNamedImports(namedBindings)) {
      for (const element of namedBindings.elements) {
        include(element.name);
      }
    }
  }
  const checkModule = (literal: ts.Expression): void => {
    const origin = checker
      .getSymbolAtLocation(literal)
      ?.declarations?.[0]?.getSourceFile();
    const name = origin && protectedSources.get(origin);
    if (name) {
      reject({ node: literal, name });
    }
  };
  const checkModuleReference = (node: ts.Node): void => {
    if (
      ts.isImportDeclaration(node) &&
      node.importClause &&
      node.importClause.phaseModifier !== ts.SyntaxKind.TypeKeyword &&
      node.importClause.namedBindings &&
      ts.isNamespaceImport(node.importClause.namedBindings)
    ) {
      checkModule(node.moduleSpecifier);
    }
    if (
      ts.isExportDeclaration(node) &&
      !node.isTypeOnly &&
      node.moduleSpecifier &&
      (!node.exportClause || ts.isNamespaceExport(node.exportClause))
    ) {
      checkModule(node.moduleSpecifier);
    }
    if (
      ts.isCallExpression(node) &&
      node.expression.kind === ts.SyntaxKind.ImportKeyword &&
      node.arguments[0]
    ) {
      checkModule(node.arguments[0]);
    }
    if (ts.isExternalModuleReference(node)) {
      checkModule(node.expression);
    }
    if (
      ts.isExportSpecifier(node) &&
      !node.isTypeOnly &&
      !node.parent.parent.isTypeOnly
    ) {
      const symbol = resolve(checker.getExportSpecifierLocalTargetSymbol(node));
      const name = symbol && guarded.get(symbol);
      if (name) {
        reject({ node, name });
      }
    }
  };
  return (node: ts.Node): void => {
    checkModuleReference(node);
    if (!ts.isIdentifier(node) || !names.has(node.text)) {
      return;
    }
    const { parent } = node;
    if (
      ts.isImportSpecifier(parent) ||
      ts.isImportClause(parent) ||
      ts.isExportSpecifier(parent) ||
      (ts.isCallExpression(parent) && parent.expression === node)
    ) {
      return;
    }
    const target = resolve(
      ts.isShorthandPropertyAssignment(parent) && parent.name === node
        ? checker.getShorthandAssignmentValueSymbol(parent)
        : checker.getSymbolAtLocation(node),
    );
    const name = target && guarded.get(target);
    if (
      !name ||
      !target ||
      (ts.isVariableDeclaration(parent) &&
        parent.name === node &&
        target.valueDeclaration === parent)
    ) {
      return;
    }
    // The feature's own default export is the declaration boundary. Other
    // value uses must remain direct calls counted by the inventory.
    if (
      ts.isExportAssignment(parent) &&
      !parent.isExportEquals &&
      parent.expression === node &&
      target.valueDeclaration?.getSourceFile() === source
    ) {
      return;
    }
    reject({ node, name });
  };
};

export default createProofReferenceCheck;
