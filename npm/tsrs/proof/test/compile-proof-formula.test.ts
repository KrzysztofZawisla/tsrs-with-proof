import { describe, expect, it } from "vite-plus/test";
import compileProofFormula from "../src/compile-proof-formula";

const compile = (formula: unknown) => {
  return compileProofFormula({
    formula,
    symbols: new Map([
      ["size", "number"],
      ["result", "boolean"],
      ["target", "string"],
    ]),
    constants: new Set(),
  });
};

describe("compileProofFormula", () => {
  const size = { Var: "size" };
  const result = { Var: "result" };
  const matches = {
    StringEq: { left: { Var: "target" }, right: { Const: "cjs" } },
  };
  it("uses integer arithmetic even when a JS product would round to equality", () => {
    const exact = compile({
      Compare: [
        "Le",
        { Mul: [size, { Const: 5 }] },
        { Mul: [{ Const: Number.MAX_SAFE_INTEGER }, { Const: 4 }] },
      ],
    });
    const edge = 7205759403792793;
    expect(edge * 5).toBe(Number.MAX_SAFE_INTEGER * 4);
    expect(exact({ size: edge })).toBe(false);
    expect(exact({ size: edge - 1 })).toBe(true);
  });
  it("keeps literal string equality separate from Boolean implication", () => {
    const rule = compile({ Implies: [matches, { Not: result }] });
    expect(rule({ target: "cjs", result: true })).toBe(false);
    expect(rule({ target: "cjs", result: false })).toBe(true);
    expect(rule({ target: "CJS" })).toBe(true);
    const equivalent = compile({ Iff: [matches, result] });
    expect(equivalent({ target: "cjs", result: true })).toBe(true);
    expect(equivalent({ target: "cjs", result: false })).toBe(false);
    expect(equivalent({ target: "es", result: true })).toBe(false);
    expect(equivalent({ target: "es", result: false })).toBe(true);
    expect(() => compile({ Iff: [matches, size] })).toThrow("mistyped");
    expect(() => {
      rule({ target: "cjs" });
    }).toThrow("Missing or mistyped");
  });
  it("evaluates subtraction, negation, conjunction and disjunction", () => {
    const predicate = compile({
      Or: [
        { And: [matches, result] },
        {
          Compare: [
            "Eq",
            { Sub: [{ Add: [size, { Const: 1 }] }, { Const: 3 }] },
            { Neg: { Const: 1 } },
          ],
        },
      ],
    });
    expect(predicate({ target: "es", size: 1 })).toBe(true);
    expect(predicate({ target: "es", size: 2 })).toBe(false);
    expect(predicate({ target: "cjs", result: true })).toBe(true);
  });
  it.each([
    { operation: "Lt", equal: false, smaller: true, larger: false },
    { operation: "Le", equal: true, smaller: true, larger: false },
    { operation: "Gt", equal: false, smaller: false, larger: true },
    { operation: "Ge", equal: true, smaller: false, larger: true },
    { operation: "Eq", equal: true, smaller: false, larger: false },
    { operation: "Ne", equal: false, smaller: true, larger: true },
  ] as const)(
    "checks comparison $operation",
    ({ operation, equal, smaller, larger }) => {
      const predicate = compile({ Compare: [operation, size, { Const: 1 }] });
      expect(predicate({ size: 1 })).toBe(equal);
      expect(predicate({ size: 0 })).toBe(smaller);
      expect(predicate({ size: 2 })).toBe(larger);
    },
  );
  it.each([
    { Or: [{ Const: true }, { Unsupported: [] }] },
    { And: [result, { Var: "missing" }] },
    { Implies: [size, result] },
    { Var: "result", Not: result },
    { Const: "truthy" },
    { Compare: ["Le", size, { Const: 0.1 }] },
    { Compare: ["new", size, { Const: 0 }] },
    { Compare: ["Le", size] },
    { StringEq: { left: { Var: "target" } } },
    { Compare: ["Le", size, { Const: Number.MAX_SAFE_INTEGER + 1 }] },
  ])(
    "rejects malformed, unsupported and mistyped formulas before running a case",
    (formula) => {
      expect(() => {
        compile(formula);
      }).toThrow();
    },
  );
});
