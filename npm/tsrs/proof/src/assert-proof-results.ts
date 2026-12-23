import type { AssertProofResultsArguments } from "./assert-proof-results.types";

// Totals alone cannot distinguish a duplicate function, a missing obligation
// or a solver returning a partial report. Require agreement at both levels.
const assertProofResults = ({
  expected,
  guardedCalls = new Set<string>(),
  verification,
}: AssertProofResultsArguments): void => {
  const { coverage, quality, report } = verification;
  const names = new Set(expected);
  const counts = [
    coverage.functions,
    coverage.verified,
    coverage.kernel_verified,
    coverage.contracted_verified,
    coverage.total_verified,
    quality.independent,
    quality.independent_contracted,
    names.size,
    report.functions.length,
  ];
  const rejected = [
    quality.conditional,
    quality.inconclusive,
    quality.assumptions,
    quality.trusted,
    coverage.unsupported,
    coverage.trusted,
    coverage.inconclusive_entries,
    coverage.failed,
    coverage.unverified,
  ];
  if (
    !expected.length ||
    counts.some((value) => {
      return value !== expected.length;
    }) ||
    rejected.some((value) => {
      return value !== 0;
    })
  ) {
    throw new Error(
      "Verification did not cover every discovered contract independently",
    );
  }
  let total = 0;
  for (const entry of report.functions) {
    if (
      !names.delete(entry.name) ||
      entry.status !== "Verified" ||
      !entry.obligations.length ||
      !entry.obligations.every((goal) => {
        return goal.proved === true;
      })
    ) {
      throw new Error(
        "Missing, duplicated or unproved obligations for " + entry.name,
      );
    }
    const hasCallProof = entry.obligations.some((goal) => {
      return goal.name === "call-requires";
    });
    if (hasCallProof !== guardedCalls.has(entry.name)) {
      throw new Error(
        "Inconsistent call precondition evidence for " + entry.name,
      );
    }
    total += entry.obligations.length;
  }
  if (
    names.size ||
    total !== coverage.proved ||
    total !== coverage.obligations
  ) {
    throw new Error("Inconsistent obligation totals in the TSRS report");
  }
};
export default assertProofResults;
