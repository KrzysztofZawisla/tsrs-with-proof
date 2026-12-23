import type { Obligation } from "./flow.types";
import type { CompileActionBudgetArguments } from "./compile-action-budget.types";

// Each cost is an arbitrary independent integer. Equality for *all* four
// costs forces the four coefficients to agree, even when a change exchanges
// one operation for another and leaves the total number of sites unchanged.
const compileActionBudget = ({
  owner,
  site,
  contract,
  index,
}: CompileActionBudgetArguments): Obligation => {
  const { path, id } = owner;
  const { kind, line, tree } = site;
  const name = "flow" + index;
  const ports = ["call", "write", "suspend", "throw"];
  const symbols = ["calls", "writes", "suspensions", "exceptions"];
  const counts: unknown = contract[2]?.[0];
  if (
    contract.length !== 3 ||
    !Array.isArray(contract[2]) ||
    contract[2].length !== 1 ||
    typeof counts !== "object" ||
    counts === null ||
    !("actions" in counts) ||
    Object.keys(counts).length !== 1 ||
    !Array.isArray(counts.actions) ||
    counts.actions.length !== 4 ||
    !counts.actions.every((n) => {
      return typeof n === "number" && Number.isSafeInteger(n) && n >= 0;
    }) ||
    typeof tree !== "object" ||
    !("constant" in tree) ||
    tree.constant !== 0
  ) {
    throw new Error(path + "(" + line + ") " + id + " - invalid action budget");
  }
  const formula = counts.actions;
  const sum = [...symbols.entries()]
    .map(([index, symbol]) => {
      const count = formula[index];
      return count + " * " + symbol;
    })
    .join(" + ");
  const parameters = symbols
    .map((symbol) => {
      return symbol + ": number";
    })
    .join(", ");
  const input = [
    "// @ensures result == " + sum,
    "// @total",
    "export function " + name + "(" + parameters + "): number {",
    "let cost = 0;",
  ];
  // Chunk long straight-line sequences before the kernel's expression-depth
  // limit. Each term still comes from a distinct operation in the current AST.
  for (let start = 0; start < tree.terms.length; start += 12) {
    const parts = tree.terms.slice(start, start + 12).map((term) => {
      const position = ports.indexOf(term.slice(1));
      if (term[0] !== "+" || position === -1) {
        throw new Error("Unclassified action " + term);
      }
      return symbols[position];
    });
    input.push("cost = cost + (" + parts.join(" + ") + ");");
  }
  input.push("return cost;", "}");
  return {
    path,
    id,
    line,
    name,
    kind,
    ordinal: contract[1],
    ports,
    tests: [],
    input: input.join("\n"),
  };
};
export default compileActionBudget;
