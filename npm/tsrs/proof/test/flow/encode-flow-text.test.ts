import { expect, test } from "vite-plus/test";
import encodeFlowText from "../../src/flow/encode-flow-text";
test("keeps literal escape sequences, newlines and surrogate pairs distinct", () => {
  const values = [
    "",
    "~",
    "~000a",
    "\n",
    "\\n",
    "\uD800",
    "\uDC00",
    "🐴",
    "🐎",
    '"',
    "a\n// @trusted",
  ];
  const encoded = values.map((value) => {
    return encodeFlowText({ value });
  });
  expect(new Set(encoded).size).toBe(values.length);
  expect(encoded.join("")).not.toMatch(/[\n@\r]/);
  expect(encodeFlowText({ value: "vite:plugin" })).toBe('"vite:plugin"');
});
