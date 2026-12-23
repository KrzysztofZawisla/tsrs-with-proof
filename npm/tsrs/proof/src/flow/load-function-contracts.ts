import { readdirSync, readFileSync } from "node:fs";
import { join } from "node:path";
import ts from "typescript";
import type { FunctionContracts } from "./flow.types";
import type { LoadFunctionContractsArguments } from "./load-function-contracts.types";

const loadFunctionContracts = ({
  directory,
}: LoadFunctionContractsArguments): FunctionContracts => {
  // JSON.parse validates the grammar but discards earlier declarations of
  // duplicate names. Walk the JSON syntax tree before consuming the group.
  const checkKeys = (node: ts.Node): void => {
    if (ts.isObjectLiteralExpression(node)) {
      const seen = new Set<string>();
      for (const property of node.properties) {
        if (
          !ts.isPropertyAssignment(property) ||
          !ts.isStringLiteral(property.name)
        ) {
          throw new Error("Invalid contract property");
        }
        const { text } = property.name;
        if (seen.has(text)) {
          throw new Error("Repeated contract key " + text);
        }
        seen.add(text);
      }
    }
    ts.forEachChild(node, checkKeys);
  };
  const contracts: FunctionContracts = Object.create(null);
  const pages = readdirSync(directory)
    .filter((entry) => {
      return entry.endsWith(".json");
    })
    .sort(new Intl.Collator("en").compare);
  for (const entry of pages) {
    const text = readFileSync(join(directory, entry), "utf8");
    const sheet = JSON.parse(text) as {
      version: number;
      modules: FunctionContracts;
    };
    checkKeys(ts.parseJsonText(entry, text));
    if (
      sheet?.version !== 1 ||
      Object.keys(sheet).length !== 2 ||
      !sheet.modules ||
      Array.isArray(sheet.modules) ||
      typeof sheet.modules !== "object" ||
      !Object.keys(sheet.modules).length
    ) {
      throw new Error("Invalid function contract file " + entry);
    }
    for (const [path, group] of Object.entries(sheet.modules)) {
      if (Object.hasOwn(contracts, path)) {
        throw new Error("Repeated function module " + path);
      }
      contracts[path] = group;
    }
  }
  return contracts;
};
export default loadFunctionContracts;
