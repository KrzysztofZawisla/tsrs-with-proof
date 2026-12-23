import type { RuntimeScalar } from "./compile-proof-formula.types";
import type { GetProofSamplesArguments } from "./get-proof-samples.types";

// The finite comparison complements the proof. Cover literal boundaries, the
// integer limits of JS, and additional boundaries selected by the project.
const getProofSamples = ({
  policy,
  constants,
  extraSamples,
}: GetProofSamplesArguments): RuntimeScalar[][] => {
  const max = Number.MAX_SAFE_INTEGER;
  const numbers = new Set([
    -max,
    -1,
    0,
    1,
    2,
    3,
    ...(extraSamples?.common?.numbers ?? []),
    2147483647,
    2147483648,
    4294967295,
    max - 2,
    max - 1,
    max,
  ]);
  const strings = new Set([
    "",
    "__other__",
    "different",
    "\u{1F527}",
    ...(extraSamples?.common?.strings ?? []),
    "__proto__",
  ]);
  const addLiteral = (literal: number | string): void => {
    if (typeof literal === "string") {
      strings.add(literal);
      strings.add(literal.toUpperCase());
      strings.add(literal + " ");
    } else {
      for (const value of [literal - 1, literal, literal + 1]) {
        if (Number.isSafeInteger(value)) {
          numbers.add(value);
        }
      }
    }
  };
  for (const literal of constants) {
    addLiteral(literal);
  }
  const byName = extraSamples?.policies;
  const specific =
    byName && Object.hasOwn(byName, policy.name)
      ? byName[policy.name]
      : undefined;
  for (const number of specific?.numbers ?? []) numbers.add(number);
  for (const text of specific?.strings ?? []) strings.add(text);
  for (const number of numbers) {
    if (!Number.isSafeInteger(number))
      throw new Error("Unsafe runtime sample for " + policy.name);
  }
  for (const text of strings) {
    if (typeof text !== "string")
      throw new Error("Invalid runtime string for " + policy.name);
  }
  const values = {
    boolean: [false, true],
    number: [...numbers],
    string: [...strings],
  };
  return policy.parameters.map(([, kind]) => {
    return values[kind];
  });
};
export default getProofSamples;
