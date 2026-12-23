import ts from "typescript";
import type {
  ProjectProofCallArguments,
  ProjectedCall,
} from "./project-proof-call.types";

// Project only a final, direct call with unchanged scalar parameters. The
// inventory checks the target binding and complete signature after discovery.
const projectProofCall = ({
  arrow,
  node,
  checker,
  fields,
  result,
  path,
}: ProjectProofCallArguments): ProjectedCall => {
  const source = node.getSourceFile();
  const line =
    source.getLineAndCharacterOfPosition(node.getStart(source)).line + 1;
  const fail = (reason: string): never => {
    throw new Error(path + "(" + line + ") - " + reason);
  };
  const { expression, parent } = node;
  if (
    !ts.isBlock(arrow.body) ||
    !ts.isReturnStatement(parent) ||
    parent !== arrow.body.statements.at(-1) ||
    !ts.isIdentifier(expression) ||
    node.typeArguments ||
    node.questionDotToken ||
    node.arguments.length !== 1
  ) {
    return fail("Expected a direct final return of a verified policy");
  }
  const options = node.arguments[0];
  const binding = checker.getSymbolAtLocation(expression);
  if (
    !binding ||
    !ts.isObjectLiteralExpression(options) ||
    !options.properties.length
  ) {
    return fail("Expected a bound policy with named scalar arguments");
  }
  if (
    binding.declarations?.some((declaration) => {
      return ts.isTypeOnlyImportOrExportDeclaration(declaration);
    })
  ) {
    return fail("A type-only reference is not a runtime policy");
  }
  const target =
    binding.flags & ts.SymbolFlags.Alias
      ? checker.getAliasedSymbol(binding)
      : binding;
  if (target.name !== expression.text) {
    return fail("Call the verified policy by its declared name");
  }
  const names = options.properties.map((property) => {
    if (
      !ts.isShorthandPropertyAssignment(property) ||
      property.objectAssignmentInitializer
    ) {
      return fail(
        "Forward only unchanged scalar parameters using shorthand properties",
      );
    }
    const key = property.name.text;
    const parameter =
      checker.getShorthandAssignmentValueSymbol(property)?.valueDeclaration;
    if (
      !fields.has(key) ||
      !parameter ||
      !ts.isBindingElement(parameter) ||
      parameter.parent.parent !== arrow.parameters[0]
    ) {
      return fail(
        "A policy argument must refer directly to its caller parameter",
      );
    }
    return key;
  });
  const signature =
    "(" +
    names
      .map((name) => {
        return name + ": " + fields.get(name);
      })
      .join(", ") +
    "): " +
    result;
  return {
    call: { target, name: expression.text, signature, line },
    replacement: expression.text + "(" + names.join(", ") + ")",
  };
};
export default projectProofCall;
