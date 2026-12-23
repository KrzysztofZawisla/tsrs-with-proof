import encodeFlowText from "./encode-flow-text";
import type { Clause, Obligation, Selection, Transfer } from "./flow.types";
import projectFlowFrame from "./project-flow-frame";
import type { CompileFlowObligationArguments } from "./compile-flow-obligation.types";

// Quantify universally over observations and the value of every outcome.
// A candidate can introduce a new source or swap two existing ones. In either
// case TSRS has to prove the old selection against the new implementation.
const compileFlowObligation = ({
  owner,
  site,
  contract,
  index,
  ordinal = 1,
}: CompileFlowObligationArguments): Obligation => {
  const { id, path } = owner;
  const { kind, line } = site;
  const name = "flow" + index;
  const fail = (reason: string): never => {
    throw new Error(
      path + "(" + line + ") " + id + " / " + kind + " - " + reason,
    );
  };
  if (!Array.isArray(contract) || contract[0] !== kind || contract.length < 2) {
    return fail("Missing or incompatible local contract");
  }
  const [, ...cases] = contract;
  const tests: string[] = [];
  const ports: string[] = [];
  const parameters: string[] = [];
  const keys = new Map<string, string>();
  const bind = ({ key, flag }: { key: string; flag: boolean }): string => {
    const list = flag ? tests : ports;
    const prefix = flag ? "condition" : "value";
    const match = flag && /^\d+ text (.*)$/.exec(key);
    const entry = prefix + " " + key;
    let symbol = keys.get(entry);
    if (symbol === undefined) {
      symbol = prefix + list.length;
      keys.set(entry, symbol);
      list.push(key);
      const scalar = flag ? ": boolean" : ": number";
      parameters.push(symbol + (match ? ": string" : scalar));
    }
    return symbol;
  };
  const condition = ({
    key,
    formula,
  }: {
    key: string;
    formula: boolean;
  }): string => {
    const variable = bind({ key, flag: true });
    const match = /^\d+ text (.*)$/.exec(key);
    if (!match) {
      return variable;
    }
    const args: unknown = JSON.parse(match[1]);
    if (
      !Array.isArray(args) ||
      args.length !== 2 ||
      typeof args[0] !== "string" ||
      typeof args[1] !== "string"
    ) {
      return fail("Invalid strict text comparison");
    }
    return (
      "(" +
      variable +
      (formula ? " == " : " === ") +
      encodeFlowText({ value: args[1] }) +
      ")"
    );
  };
  // Pairwise disjoint Boolean cubes are exhaustive exactly when their sizes
  // add up to the whole space. Check this before asking TSRS for implications.
  const conditions: Map<string, boolean>[] = [];
  let width = 0;
  const validateOutcome = (target: unknown): void => {
    if (
      typeof target === "object" &&
      target !== null &&
      !Array.isArray(target)
    ) {
      if ("constant" in target) {
        if (
          !Number.isSafeInteger(target.constant) ||
          !("terms" in target) ||
          !Array.isArray(target.terms) ||
          !target.terms.every((term: unknown) => {
            return typeof term === "string" && /^[+-]./.test(term);
          }) ||
          Object.keys(target).length !== 2
        ) {
          fail("Invalid quantity");
        }
      } else if (
        !("literal" in target) ||
        typeof target.literal !== "string" ||
        Object.keys(target).length !== 1
      ) {
        fail("Invalid literal");
      }
    } else if (
      typeof target !== "boolean" &&
      (typeof target !== "string" || !target)
    ) {
      fail("Invalid contract outcome");
    }
  };
  const readCase = (row: Clause): void => {
    if (!Array.isArray(row) || !row.length) {
      fail("Malformed local contract row");
    }
    const [target, ...guards] = row;
    validateOutcome(target);
    const terms = new Map<string, boolean>();
    for (const guard of guards) {
      if (
        typeof guard !== "string" ||
        !/^[+-]./.test(guard) ||
        terms.has(guard.slice(1))
      ) {
        fail("Invalid or repeated observation");
      }
      terms.set(guard.slice(1), guard[0] === "+");
    }
    if (terms.size > 32 || conditions.length >= 64) {
      fail("Split large contracts into local decisions");
    }
    for (const other of conditions) {
      let disjoint = false;
      for (const [key, value] of terms) {
        if (other.has(key) && other.get(key) !== value) {
          disjoint = true;
          break;
        }
      }
      if (!disjoint) {
        fail("Overlapping local contract cases");
      }
    }
    conditions.push(terms);
    width += 2 ** -terms.size;
  };
  for (const row of cases) {
    readCase(row);
  }
  if (width !== 1) {
    fail("Incomplete local contract");
  }
  const booleans = cases.every(([outcome]) => {
    return typeof outcome === "boolean";
  });
  const text = cases.every(([outcome]) => {
    return typeof outcome === "object" && "literal" in outcome;
  });
  const quantity = cases.every(([outcome]) => {
    return typeof outcome === "object" && "constant" in outcome;
  });
  const result = (target: Transfer): string => {
    if (booleans) {
      if (typeof target !== "boolean") {
        return fail("Expected a Boolean outcome");
      }
      return String(target);
    }
    if (text) {
      if (typeof target !== "object" || !("literal" in target)) {
        return fail("Expected a text literal");
      }
      return encodeFlowText({ value: target.literal });
    }
    if (quantity) {
      if (typeof target !== "object" || !("constant" in target)) {
        return fail("Expected an integer expression");
      }
      let expression = String(target.constant);
      for (const term of target.terms) {
        expression +=
          " " + term[0] + " " + bind({ key: term.slice(1), flag: false });
      }
      return "(" + expression + ")";
    }
    const key =
      typeof target === "string" ? target : "literal " + JSON.stringify(target);
    return bind({ key, flag: false });
  };
  const annotations: string[] = [];
  for (const [position, [outcome]] of cases.entries()) {
    const facts: string[] = [];
    for (const [key, positive] of conditions[position]) {
      facts.push((positive ? "" : "!") + condition({ key, formula: true }));
    }
    const conclusion = "result == " + result(outcome);
    annotations.push(
      "// @ensures " +
        (facts.length ? "(" + facts.join(" && ") + ") => " : "") +
        conclusion,
    );
  }
  const scalar = text ? "string" : "number";
  const type = booleans ? "boolean" : scalar;
  const emit = (tree: Selection): string => {
    if (typeof tree !== "object" || !("test" in tree)) {
      if (site.frame) {
        return projectFlowFrame({
          frame: site.frame,
          value: result(tree),
          type,
          parameter: (key) => {
            return bind({ key, flag: false });
          },
        });
      }
      if (quantity && typeof tree === "object" && "constant" in tree) {
        const body = ["let total = " + tree.constant + ";"];
        for (const term of tree.terms) {
          body.push(
            "total = total " +
              term[0] +
              " " +
              bind({ key: term.slice(1), flag: false }) +
              ";",
          );
        }
        body.push("return total;");
        return "{ " + body.join(" ") + " }";
      }
      return "return " + result(tree) + ";";
    }
    const test = condition({ key: tree.test, formula: false });
    return "if (" + test + ") { " + emit(tree.yes) + " } " + emit(tree.no);
  };
  const implementation = emit(site.tree);

  const header =
    "export function " + name + "(" + parameters.join(", ") + "): " + type;
  const input = [
    ...annotations,
    "// @total",
    header + " { " + implementation + " }",
  ].join("\n");
  return {
    name,
    path,
    id,
    line,
    kind,
    ordinal,
    input,
    ports,
    tests,
    policy: site.policy,
  };
};
export default compileFlowObligation;
