import ts from "typescript";
import projectProofCall from "./project-proof-call";
import type { ProofUnit, ScalarType } from "./proof-workspace.types";

type Projection = {
  source: ts.SourceFile;
  path: string;
  statement: ts.Statement;
  checker: ts.TypeChecker;
  contract: string;
};

const projectContract = ({
  source,
  path,
  statement,
  checker,
  contract,
}: Projection): ProofUnit => {
  const line =
    source.getLineAndCharacterOfPosition(statement.getStart(source)).line + 1;
  const fail = (reason: string): never => {
    throw new Error(`${path}(${line}) - ${reason}`);
  };
  const clauses = contract.split(/\r?\n/);
  if (
    !clauses.every((c) => {
      return /^\/\/ @(?:requires .+|ensures .+|total)$/.test(c);
    }) ||
    !clauses.some((c) => {
      return c.startsWith("// @ensures ");
    }) ||
    clauses.filter((c) => {
      return c === "// @total";
    }).length !== 1
  ) {
    return fail("Each policy requires an explicit guarantee and @total");
  }
  if (
    !ts.isVariableStatement(statement) ||
    !(statement.declarationList.flags & ts.NodeFlags.Const) ||
    statement.declarationList.declarations.length !== 1
  ) {
    return fail("Attach contracts to a single const declaration");
  }
  const [binding] = statement.declarationList.declarations;
  const arrow = binding.initializer;
  if (
    !ts.isIdentifier(binding.name) ||
    !arrow ||
    !ts.isArrowFunction(arrow) ||
    arrow.modifiers?.length ||
    arrow.typeParameters ||
    arrow.parameters.length !== 1 ||
    !ts.isBlock(arrow.body)
  ) {
    return fail(
      "Expected a synchronous policy with one argument and a block body",
    );
  }
  const symbol = checker.getSymbolAtLocation(binding.name);
  if (!symbol) {
    return fail("Cannot resolve policy binding");
  }
  const scalar = (type: ts.TypeNode | undefined): ScalarType => {
    switch (type?.kind) {
      case ts.SyntaxKind.NumberKeyword:
        return "number";
      case ts.SyntaxKind.StringKeyword:
        return "string";
      case ts.SyntaxKind.BooleanKeyword:
        return "boolean";
      default:
        return fail(
          "Only explicit number, boolean and string types can cross the scalar proof boundary",
        );
    }
  };
  const [argument] = arrow.parameters;
  if (
    argument.initializer ||
    argument.questionToken ||
    argument.dotDotDotToken ||
    !argument.type
  ) {
    return fail("Optional, default and rest parameters are unsupported");
  }
  const fields = new Map<string, ScalarType>();
  const bindings: [string, ScalarType][] = [];
  const signature = (): string => {
    if (ts.isIdentifier(argument.name)) {
      const type = scalar(argument.type);
      bindings.push([argument.name.text, type]);
      return argument.name.text + ": " + type;
    }
    if (!ts.isObjectBindingPattern(argument.name) || !argument.type) {
      return fail("Expected a named options object");
    }
    let shape = argument.type;
    if (ts.isTypeReferenceNode(shape)) {
      const imported = checker.getSymbolAtLocation(shape.typeName);
      if (!imported || shape.typeArguments) {
        return fail("Unresolved or generic options type");
      }
      const resolved =
        imported.flags & ts.SymbolFlags.Alias
          ? checker.getAliasedSymbol(imported)
          : imported;
      const [alias] = resolved.declarations ?? [];
      if (!alias || !ts.isTypeAliasDeclaration(alias) || alias.typeParameters) {
        return fail("Options must use a concrete type alias");
      }
      shape = alias.type;
    }
    if (!ts.isTypeLiteralNode(shape)) {
      return fail("Options must be a plain type literal");
    }
    const names = argument.name.elements.map((element) => {
      if (
        !ts.isIdentifier(element.name) ||
        element.propertyName ||
        element.initializer ||
        element.dotDotDotToken
      ) {
        return fail(
          "Renamed, nested, default and rest bindings are unsupported",
        );
      }
      return element.name.text;
    });
    if (
      !names.length ||
      new Set(names).size !== names.length ||
      shape.members.length !== names.length
    ) {
      return fail("Options and destructured fields differ");
    }
    for (const field of shape.members) {
      if (
        !ts.isPropertySignature(field) ||
        field.questionToken ||
        !ts.isIdentifier(field.name)
      ) {
        return fail("Expected required scalar fields");
      }
      fields.set(field.name.text, scalar(field.type));
    }
    return names
      .map((name) => {
        const type = fields.get(name);
        if (!type) {
          return fail("Missing field " + name);
        }
        bindings.push([name, type]);
        return name + ": " + type;
      })
      .join(", ");
  };
  const body = arrow.body;
  const parameters = signature();
  const result = scalar(arrow.type);
  let bodyText = body.getText(source);
  let call: ProofUnit["call"];
  const checkClosed = (node: ts.Node): void => {
    if (ts.isCallExpression(node)) {
      const projection = projectProofCall({
        arrow,
        node,
        checker,
        fields,
        result,
        path,
      });
      const start = body.getStart(source);
      bodyText =
        bodyText.slice(0, node.getStart(source) - start) +
        projection.replacement +
        bodyText.slice(node.end - start);
      call = projection.call;
      return;
    }
    if (
      ts.isFunctionLike(node) ||
      ts.isClassLike(node) ||
      node.kind === ts.SyntaxKind.ThisKeyword ||
      node.kind === ts.SyntaxKind.SuperKeyword ||
      ts.isAsExpression(node) ||
      ts.isTypeAssertionExpression(node) ||
      ts.isNonNullExpression(node) ||
      ts.isElementAccessExpression(node) ||
      ts.isPropertyAccessExpression(node) ||
      ts.isTaggedTemplateExpression(node) ||
      ts.isArrayLiteralExpression(node) ||
      ts.isObjectLiteralExpression(node) ||
      ts.isNewExpression(node)
    ) {
      return fail("Policy bodies must be closed scalar computations");
    }
    if (ts.isIdentifier(node)) {
      const declaration = checker.getSymbolAtLocation(node)?.valueDeclaration;
      if (
        !declaration ||
        declaration.getSourceFile() !== source ||
        declaration.pos < arrow.pos ||
        declaration.end > arrow.end
      ) {
        return fail("Captured or unresolved binding " + node.text);
      }
    }
    ts.forEachChild(node, checkClosed);
  };
  checkClosed(body);
  // A scoped package literal such as "@scope/name" is data. Directives
  // inside policy comments must never be passed through to the solver.
  const scanner = ts.createScanner(
    ts.ScriptTarget.Latest,
    false,
    ts.LanguageVariant.Standard,
    body.getText(source),
  );
  for (
    let kind = scanner.scan();
    kind !== ts.SyntaxKind.EndOfFileToken;
    kind = scanner.scan()
  ) {
    if (
      kind !== ts.SyntaxKind.StringLiteral &&
      scanner.getTokenText().includes("@")
    ) {
      return fail("Unexpected annotation inside a scalar policy");
    }
  }
  const name = binding.name.text;
  const input = `${contract}\nexport function ${name}(${parameters}): ${result} ${bodyText}`;
  const optionsSignature = fields.size
    ? "(" + parameters + "): " + result
    : undefined;
  const hasPrecondition = clauses.some((clause) => {
    return clause.startsWith("// @requires ");
  });
  return {
    name,
    symbol,
    path,
    line,
    input,
    replay: {
      name,
      path,
      parameters: bindings,
      resultType: result,
      namedArguments: fields.size > 0,
    },
    optionsSignature,
    call,
    hasPrecondition,
  };
};
export default projectContract;
