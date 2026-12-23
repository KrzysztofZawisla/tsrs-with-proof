import ts from "typescript";
import type { GetFlowDestinationArguments } from "./get-flow-destination.types";

// An abrupt completion crosses pending finally blocks from the inside
// out. A catch cannot catch its own exceptions. Pending completions are
// resumed only when the corresponding finally block completes normally.
const getFlowDestination = ({
  node,
  owner,
  kind,
  point,
}: GetFlowDestinationArguments): string => {
  const via: string[] = [];
  const targetsLoop = (candidate: ts.Node): boolean => {
    if (kind === "break" && ts.isSwitchStatement(candidate)) {
      return true;
    }
    return (
      (kind === "break" || kind === "continue") &&
      ts.isIterationStatement(candidate, false)
    );
  };
  const finish = (): string => {
    const asynchronous = ts.getModifiers(owner)?.some((modifier) => {
      return modifier.kind === ts.SyntaxKind.AsyncKeyword;
    });
    const result = kind === "throw" ? "reject" : "async return";
    return asynchronous ? result : kind;
  };
  const jump = ["break", "continue"].includes(kind);
  let child = node;
  while (child !== owner) {
    const parent = child.parent;
    if (ts.isTryStatement(parent)) {
      if (kind === "throw" && parent.tryBlock === child && parent.catchClause) {
        return [...via, "catch " + point(parent)].join(" then ");
      }
      if (parent.finallyBlock && parent.finallyBlock !== child) {
        via.push("finally " + point(parent));
      }
    }
    if (targetsLoop(parent)) {
      return [...via, kind + " " + point(parent)].join(" then ");
    }
    child = parent;
  }
  if (jump) {
    throw new Error("Missing loop or switch target");
  }
  return [...via, finish()].join(" then ");
};
export default getFlowDestination;
