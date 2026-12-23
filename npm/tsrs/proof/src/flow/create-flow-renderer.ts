import ts from "typescript";
import type { Render } from "./flow.types";
import type { CreateFlowRendererArguments } from "./create-flow-renderer.types";

// Preserve literals and token boundaries. An inline callback is a separate
// contract, never a sequence of effects in its enclosing function.
const createFlowRenderer = ({
  source,
  names,
}: CreateFlowRendererArguments): { describeNode: Render } => {
  const cache = new WeakMap<ts.Node, string>();
  const joinTokens = (parts: readonly ts.Node[]): string => {
    let text = "";
    for (const part of parts) {
      const value = describeNode(part);
      if (text && /[\w$+-]$/.test(text) && /^[\w$+-]/.test(value)) {
        text += " ";
      }
      text += value;
    }
    return text;
  };
  const describeNode = (node: ts.Node): string => {
    if (ts.isJSDoc(node)) {
      return "";
    }
    if (ts.isFunctionLike(node) && names.has(node)) {
      return "〈" + names.get(node) + "〉";
    }
    if (
      ts.isAsExpression(node) ||
      ts.isSatisfiesExpression(node) ||
      ts.isTypeAssertionExpression(node) ||
      ts.isNonNullExpression(node)
    ) {
      return describeNode(node.expression);
    }
    const cached = cache.get(node);
    if (cached !== undefined) {
      return cached;
    }
    const parts = node.getChildren(source);
    const text = parts.length ? joinTokens(parts) : node.getText(source);
    cache.set(node, text);
    return text;
  };
  return { describeNode };
};
export default createFlowRenderer;
