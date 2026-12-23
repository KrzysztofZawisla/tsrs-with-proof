import ts from "typescript";
import createFlowRenderer from "./create-flow-renderer";
import type { FlowFunction, FunctionFlow } from "./flow.types";
import projectFunctionFlow from "./project-function-flow";
import type { CollectFunctionFlowsArguments } from "./collect-function-flows.types";

const collectFunctionFlows = ({
  files,
  checker,
  inventory,
}: CollectFunctionFlowsArguments): FunctionFlow[] => {
  const results: FunctionFlow[] = [];
  const targets = new Map(
    inventory.units.map((unit) => {
      return [unit.symbol, unit];
    }),
  );
  const resolvePolicy = (call: ts.CallExpression) => {
    const called = checker.getSymbolAtLocation(call.expression);
    if (!called) {
      return undefined;
    }
    const resolved =
      called.flags & ts.SymbolFlags.Alias
        ? checker.getAliasedSymbol(called)
        : called;
    return targets.get(resolved);
  };
  const entries = new Map(
    inventory.modules.map((module) => {
      return [module.path, module];
    }),
  );
  const skip = new Set<ts.Node>();
  for (const { symbol } of inventory.units) {
    const declaration = symbol.valueDeclaration;
    if (
      !declaration ||
      !ts.isVariableDeclaration(declaration) ||
      !declaration.initializer
    ) {
      throw new Error("Missing scalar flow binding");
    }
    skip.add(declaration.initializer);
  }
  for (const { path, kind, source } of files) {
    if (kind === "test" || kind === "declaration") {
      continue;
    }
    const declared = entries.get(path);
    if (!declared) {
      throw new Error("Unindexed source " + path);
    }
    const owners: { owner: FlowFunction; id: string; depth: number }[] = [];
    const names = new Map<ts.Node, string>();
    const occurrences = new Map<string, number>();
    let direct = 0;
    const visit = ({
      node,
      depth,
      parent,
    }: {
      node: ts.Node;
      depth: number;
      parent: string;
    }): void => {
      if (ts.isTypeNode(node)) {
        return;
      }
      let prefix = parent;
      let level = depth;
      if (ts.isFunctionLike(node) && "body" in node && node.body) {
        const host = node.parent;
        const name =
          node.name ??
          (ts.isVariableDeclaration(host) ||
          ts.isPropertyAssignment(host) ||
          ts.isPropertyDeclaration(host) ||
          ts.isBindingElement(host)
            ? host.name
            : undefined);
        const label = (): string => {
          if (name) {
            return name.getText(source);
          }
          if (ts.isConstructorDeclaration(node)) {
            return "constructor";
          }
          if (ts.isCallExpression(host) || ts.isNewExpression(host)) {
            const called = host.expression;
            if (ts.isIdentifier(called)) {
              return called.text + " callback";
            }
            if (ts.isPropertyAccessExpression(called)) {
              return called.name.text + " callback";
            }
          }
          return "anonymous";
        };
        const base = parent + label();
        const count = (occurrences.get(base) ?? 0) + 1;
        occurrences.set(base, count);
        const id = base + "#" + count;
        names.set(node, id);
        if (skip.has(node)) {
          direct++;
        } else {
          owners.push({ owner: node as FlowFunction, id, depth });
        }
        prefix = id + "/";
        level++;
      }
      ts.forEachChild(node, (child) => {
        visit({ node: child, depth: level, parent: prefix });
      });
    };
    visit({ node: source, depth: 0, parent: "" });
    if (
      direct !== declared.contracts.length ||
      direct + owners.length !== declared.functions ||
      new Set(names.values()).size !== names.size
    ) {
      throw new Error("Function coverage mismatch in " + path);
    }
    const { describeNode } = createFlowRenderer({ source, names });
    for (const { owner, id, depth } of owners) {
      const position = source.getLineAndCharacterOfPosition(
        owner.getStart(source),
      );
      const sites = projectFunctionFlow({
        owner,
        describeNode,
        source,
        resolvePolicy,
      });
      results.push({
        path,
        id,
        depth,
        line: position.line + 1,
        column: position.character + 1,
        sites,
      });
    }
  }
  return results;
};
export default collectFunctionFlows;
