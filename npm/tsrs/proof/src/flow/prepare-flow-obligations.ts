import compileActionBudget from "./compile-action-budget";
import type { Contract, Obligation, Rule } from "./flow.types";
import prepareFlowSlices from "./prepare-flow-slices";
import type { PrepareFlowObligationsArguments } from "./prepare-flow-obligations.types";

// Ordinals count occurrences of a kind within a single lexical function.
// This makes line changes harmless, without letting a property migrate from
// one callback to its sibling. Check both directions of the inventory.
const prepareFlowObligations = ({
  flows,
  contracts,
}: PrepareFlowObligationsArguments): Obligation[] => {
  const programs: Obligation[] = [];
  const check = ({
    owner,
    rules,
  }: {
    owner: (typeof flows)[number];
    rules: Rule[];
  }): void => {
    const { path, id } = owner;
    const checked = new Set<number>();
    const budgetCount = owner.sites.filter(({ kind }) => {
      return kind === "direct actions" || kind === "loop actions";
    }).length;
    const bindings = owner.sites.filter(({ kind }) => {
      return kind.startsWith("bind ") || kind.startsWith("supply ");
    });
    let checkedBindings = 0;
    let checkedBudgets = 0;
    for (const rule of rules) {
      if (
        !Array.isArray(rule) ||
        !Number.isSafeInteger(rule[1]) ||
        rule[1] < 1 ||
        typeof rule[0] !== "string"
      ) {
        throw new Error("Invalid function rule for " + path + " " + id);
      }
      const [kind, ordinal, ...cases] = rule;
      let seen = 0;
      const index = owner.sites.findIndex((site) => {
        if (site.kind !== kind) {
          return false;
        }
        seen++;
        return seen === ordinal;
      });
      if (index < 0 || checked.has(index)) {
        throw new Error(
          path +
            "(" +
            owner.line +
            ") " +
            id +
            " - missing or repeated " +
            kind +
            " #" +
            ordinal,
        );
      }
      checked.add(index);
      if (kind === "direct actions" || kind === "loop actions") {
        programs.push(
          compileActionBudget({
            owner,
            site: owner.sites[index],
            contract: rule,
            index: programs.length,
          }),
        );
        checkedBudgets++;
        continue;
      }
      if (kind.startsWith("bind ") || kind.startsWith("supply ")) {
        checkedBindings++;
      }
      const contract: Contract = [kind, ...cases];
      programs.push(
        ...prepareFlowSlices({
          owner,
          site: owner.sites[index],
          contract,
          ordinal,
          index: programs.length,
        }),
      );
    }
    if (
      !budgetCount ||
      checkedBudgets !== budgetCount ||
      checkedBindings !== bindings.length ||
      checked.size === checkedBudgets + checkedBindings
    ) {
      throw new Error(
        "Each function needs a behavior contract, all input bindings, policy arguments and all action budgets in " +
          path +
          " " +
          id,
      );
    }
  };
  const remaining = new Map(
    Object.entries(contracts).map(([path, group]) => {
      if (
        !group ||
        typeof group !== "object" ||
        Array.isArray(group) ||
        !Object.keys(group).length
      ) {
        throw new Error("Empty contract group for " + path);
      }
      return [path, new Map(Object.entries(group))];
    }),
  );
  for (const owner of flows) {
    const { id, path } = owner;
    const group = remaining.get(path);
    const rules = group?.get(id);
    if (!group || !Array.isArray(rules) || !rules.length) {
      throw new Error(
        "Missing function contract for " + path + "(" + owner.line + ") " + id,
      );
    }
    group.delete(id);
    if (!group.size) {
      remaining.delete(path);
    }
    check({ owner, rules });
  }
  for (const [path, group] of remaining) {
    throw new Error(
      "Removed or renamed function with a contract in " +
        path +
        " " +
        [...group.keys()].join(", "),
    );
  }
  if (!programs.length) {
    throw new Error("Missing function proofs");
  }
  return programs;
};
export default prepareFlowObligations;
