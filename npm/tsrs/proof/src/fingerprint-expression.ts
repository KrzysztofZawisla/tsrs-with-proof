import { createHash } from "node:crypto";
import ts from "typescript";

// Use tokens from an already parsed source file. Do not execute user code,
// stringify runtime values, or replace unrecognized expressions with true.
const fingerprintExpression = (node: ts.Node): string => {
  const digest = createHash("sha256");
  const source = node.getSourceFile();
  const visit = (part: ts.Node): void => {
    if (ts.isTypeNode(part) || ts.isJSDoc(part)) {
      return;
    }
    if (
      ts.isParenthesizedExpression(part) ||
      ts.isAsExpression(part) ||
      ts.isNonNullExpression(part) ||
      ts.isSatisfiesExpression(part)
    ) {
      visit(part.expression);
      return;
    }
    const children = part.getChildren(source);
    if (!children.length) {
      if (
        part.kind === ts.SyntaxKind.CommaToken ||
        part.kind === ts.SyntaxKind.SemicolonToken
      ) {
        return;
      }
      const token = ts.isStringLiteral(part)
        ? part.text
        : part.getText(source).replaceAll("\r\n", "\n");
      digest.update(JSON.stringify([part.kind, token]));
      return;
    }
    digest.update("(" + String(part.kind));
    for (const child of children) {
      visit(child);
    }
    digest.update(")");
  };
  visit(node);
  return digest.digest("hex");
};
export default fingerprintExpression;
