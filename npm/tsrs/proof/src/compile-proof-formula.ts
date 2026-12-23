import assert from "node:assert/strict";
import type { ScalarType } from "./proof-workspace.types";
import type {
  CompileProofFormulaArguments,
  FormulaContext,
  FormulaValue,
  ReadValue,
  RuntimeScalar,
} from "./compile-proof-formula.types";

const isPlainObject = (value: unknown): boolean => {
  if (!value || typeof value !== "object") return false;
  const prototype = Object.getPrototypeOf(value);
  return prototype === null || prototype === Object.prototype;
};

// Compile both sides even when evaluation will short-circuit. A new solver
// expression must not be mistaken for a false premise or ignored as dead code.
const compileProofFormula = ({
  formula,
  symbols,
  constants,
}: CompileProofFormulaArguments): ((context: FormulaContext) => boolean) => {
  const exact = (value: RuntimeScalar): FormulaValue => {
    assert(
      typeof value !== "number" || Number.isSafeInteger(value),
      "Expected a safe integer in the runtime comparison",
    );
    return typeof value === "number" ? BigInt(value) : value;
  };
  type Parse = { node: unknown; expected: ScalarType };
  const entry = (node: unknown): [string, unknown] => {
    assert(
      isPlainObject(node) && node && typeof node === "object",
      "Expected a TSRS expression",
    );
    const keys = Object.entries(node);
    assert.equal(keys.length, 1, "Expected one TSRS operator");
    return keys[0];
  };
  const comparison = (
    operator: unknown,
  ): ((values: { left: bigint; right: bigint }) => boolean) => {
    switch (operator) {
      case "Lt":
        return ({ left, right }) => {
          return left < right;
        };
      case "Le":
        return ({ left, right }) => {
          return left <= right;
        };
      case "Gt":
        return ({ left, right }) => {
          return left > right;
        };
      case "Ge":
        return ({ left, right }) => {
          return left >= right;
        };
      case "Eq":
        return ({ left, right }) => {
          return left === right;
        };
      case "Ne":
        return ({ left, right }) => {
          return left !== right;
        };
      default:
        throw new Error("Unsupported TSRS comparison");
    }
  };
  const number = (node: unknown) => {
    const read = parse({ node, expected: "number" });
    return (args: FormulaContext): bigint => {
      const value = read(args);
      assert(typeof value === "bigint");
      return value;
    };
  };
  const bool = (node: unknown) => {
    const read = parse({ node, expected: "boolean" });
    return (args: FormulaContext): boolean => {
      const value = read(args);
      assert(typeof value === "boolean");
      return value;
    };
  };
  const arithmetic = ({
    tag,
    operands,
  }: {
    tag: string;
    operands: unknown;
  }): ReadValue => {
    if (tag === "Neg") {
      const read = number(operands);
      return (args) => {
        return -read(args);
      };
    }
    assert(
      Array.isArray(operands) && operands.length === 2,
      "Invalid TSRS arithmetic",
    );
    const left = number(operands[0]),
      right = number(operands[1]);
    switch (tag) {
      case "Add":
        return (args) => {
          return left(args) + right(args);
        };
      case "Sub":
        return (args) => {
          return left(args) - right(args);
        };
      case "Mul":
        return (args) => {
          return left(args) * right(args);
        };
      default:
        throw new Error("Unsupported TSRS arithmetic " + tag);
    }
  };
  const logical = ({
    tag,
    operands,
  }: {
    tag: string;
    operands: unknown;
  }): ReadValue => {
    if (tag === "Not") {
      const read = bool(operands);
      return (args) => {
        return !read(args);
      };
    }
    if (tag === "StringEq") {
      assert(
        isPlainObject(operands) &&
          operands &&
          typeof operands === "object" &&
          "left" in operands &&
          "right" in operands &&
          Object.keys(operands).length === 2,
        "Invalid string comparison",
      );
      const left = parse({ node: operands.left, expected: "string" }),
        right = parse({ node: operands.right, expected: "string" });
      return (args) => {
        return left(args) === right(args);
      };
    }
    if (tag === "Compare") {
      assert(
        Array.isArray(operands) && operands.length === 3,
        "Invalid TSRS comparison",
      );
      const compare = comparison(operands[0]),
        left = number(operands[1]),
        right = number(operands[2]);
      return (args) => {
        return compare({ left: left(args), right: right(args) });
      };
    }
    assert(
      Array.isArray(operands) && operands.length === 2,
      "Unsupported TSRS logical expression " + tag,
    );
    const left = bool(operands[0]),
      right = bool(operands[1]);
    switch (tag) {
      case "And":
        return (args) => {
          return left(args) && right(args);
        };
      case "Or":
        return (args) => {
          return left(args) || right(args);
        };
      case "Implies":
        return (args) => {
          return !left(args) || right(args);
        };
      case "Iff":
        return (args) => {
          return left(args) === right(args);
        };
      default:
        throw new Error("Unsupported TSRS logical operator " + tag);
    }
  };
  const parse = ({ node, expected }: Parse): ReadValue => {
    const [tag, operands] = entry(node);
    if (tag === "Var") {
      assert(
        typeof operands === "string" && symbols.get(operands) === expected,
        "Unknown or mistyped TSRS variable",
      );
      return (args) => {
        assert(
          Object.hasOwn(args, operands) && typeof args[operands] === expected,
          "Missing or mistyped runtime variable " + operands,
        );
        return exact(args[operands]);
      };
    }
    if (tag === "Const") {
      assert(
        typeof operands === "number" ||
          typeof operands === "string" ||
          typeof operands === "boolean",
        "Invalid TSRS constant",
      );
      assert.equal(typeof operands, expected, "Mistyped TSRS constant");
      if (typeof operands !== "boolean") {
        constants.add(operands);
      }
      const value = exact(operands);
      return () => {
        return value;
      };
    }
    if (expected === "number") {
      return arithmetic({ tag, operands });
    }
    assert.equal(expected, "boolean", "Unsupported TSRS string expression");
    return logical({ tag, operands });
  };
  return bool(formula);
};

export default compileProofFormula;
