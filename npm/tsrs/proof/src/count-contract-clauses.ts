import ts from "typescript";
import type { CountContractClausesArguments } from "./count-contract-clauses.types";

const directive =
  /@(?:requires|ensures|total|assume|trusted|signals|invariant|decreases|assert|axiom|modifies|pure|noThrow|no_throw)\b/;
const allowed = /^\/\/[ \t]*@(?:requires|ensures|total)\b/;

// The parser has already distinguished comments from strings, regular
// expressions and template literal contents. Inspect each trivia range once.
const countContractClauses = ({
  source,
  path,
}: CountContractClausesArguments): number => {
  const text = source.text;
  if (!directive.test(text)) {
    return 0;
  }
  const visited = new Set<number>();
  let count = 0;
  const read = (range: ts.CommentRange): void => {
    if (visited.has(range.pos)) {
      return;
    }
    visited.add(range.pos);
    const comment = text.slice(range.pos, range.end);
    if (!directive.test(comment)) {
      return;
    }
    const line = source.getLineAndCharacterOfPosition(range.pos);
    const prefix = text.slice(range.pos - line.character, range.pos);
    if (
      !allowed.test(comment) ||
      prefix.trim() ||
      directive.test(comment.slice(comment.indexOf("@") + 1))
    ) {
      throw new Error(
        path +
          "(" +
          (line.line + 1) +
          ") - unsupported, embedded or inline proof directive",
      );
    }
    count++;
  };
  const visit = (node: ts.Node): void => {
    if (ts.isJSDoc(node)) {
      return;
    }
    if (ts.isToken(node)) {
      const start = node.getFullStart();
      ts.getLeadingCommentRanges(text, start)?.forEach(read);
      ts.getTrailingCommentRanges(text, start)?.forEach(read);
      return;
    }
    node.getChildren(source).forEach(visit);
  };
  visit(source);
  return count;
};
export default countContractClauses;
