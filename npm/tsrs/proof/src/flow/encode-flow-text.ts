import type { EncodeFlowTextArguments } from "./encode-flow-text.types";

// TSRS accepts unescaped quoted text. Map every other string to a disjoint
// alphabet of UTF-16 code units, including lone surrogates. No source text
// from the contract is interpolated as executable code.
const encodeFlowText = ({ value }: EncodeFlowTextArguments): string => {
  const spelling = /^[a-zA-Z0-9 ._:,/-]*$/.test(value)
    ? value
    : "~" +
      value
        .split("")
        .map((character) => {
          return character.charCodeAt(0).toString(16).padStart(4, "0");
        })
        .join("");
  return JSON.stringify(spelling);
};
export default encodeFlowText;
