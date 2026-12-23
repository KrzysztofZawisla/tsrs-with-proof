import { expect, test } from "vite-plus/test";
import assertProofResults from "../src/assert-proof-results";
import type { Verification } from "../src/assert-proof-results.types";
const complete = (): Verification => {
  const functions = ["one", "two"].map((name) => {
    return { name, status: "Verified", obligations: [{ proved: true }] };
  });
  return {
    report: { functions },
    quality: {
      independent: 2,
      independent_contracted: 2,
      conditional: 0,
      inconclusive: 0,
      assumptions: 0,
      trusted: 0,
    },
    coverage: {
      functions: 2,
      verified: 2,
      kernel_verified: 2,
      contracted_verified: 2,
      total_verified: 2,
      obligations: 2,
      proved: 2,
      unsupported: 0,
      trusted: 0,
      failed: 0,
      unverified: 0,
      inconclusive_entries: 0,
    },
  };
};
const expected = ["one", "two"];
test("accepts independent kernel proofs with one verified result per obligation", () => {
  expect(() => {
    assertProofResults({ expected, verification: complete() });
  }).not.toThrow();
});
test.each(["conditional", "assumptions", "trusted", "inconclusive"] as const)(
  "fails on %s evidence even with complete totals",
  (metric) => {
    const verification = complete();
    verification.quality[metric] = 1;
    expect(() => {
      assertProofResults({ expected, verification });
    }).toThrow("independently");
  },
);
test("rejects duplicated functions and a false goal hidden by successful totals", () => {
  const verification = complete();
  const [first, second] = verification.report.functions;
  first.name = second.name;
  expect(() => {
    assertProofResults({ expected, verification });
  }).toThrow("duplicated");
  first.name = "one";
  second.obligations[0].proved = false;
  expect(() => {
    assertProofResults({ expected, verification });
  }).toThrow("unproved");
  second.obligations = [];
  expect(() => {
    assertProofResults({ expected, verification });
  }).toThrow("Missing");
});
test("rejects different obligation totals and a missing kernel result", () => {
  const verification = complete();
  verification.coverage.proved = 3;
  expect(() => {
    assertProofResults({ expected, verification });
  }).toThrow("totals");
  verification.coverage.kernel_verified = 1;
  expect(() => {
    assertProofResults({ expected, verification });
  }).toThrow("independently");
});

test("requires explicit proved call-requires evidence for a projected call", () => {
  const verification = complete();
  const guardedCalls = new Set(["one"]);
  expect(() => {
    assertProofResults({ expected, verification, guardedCalls });
  }).toThrow("call precondition");
  verification.report.functions[0].obligations[0].name = "call-requires";
  expect(() => {
    assertProofResults({ expected, verification, guardedCalls });
  }).not.toThrow();
  expect(() => {
    assertProofResults({ expected, verification });
  }).toThrow("call precondition");
});
