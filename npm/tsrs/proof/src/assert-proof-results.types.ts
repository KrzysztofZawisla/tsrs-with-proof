type Verification = {
  report: {
    functions: {
      name: string;
      status: string;
      obligations: { name?: string; proved: boolean }[];
    }[];
  };
  quality: {
    independent: number;
    independent_contracted: number;
    conditional: number;
    inconclusive: number;
    assumptions: number;
    trusted: number;
  };
  coverage: {
    functions: number;
    verified: number;
    kernel_verified: number;
    failed: number;
    unverified: number;
    inconclusive_entries: number;
    trusted: number;
    contracted_verified: number;
    total_verified: number;
    obligations: number;
    proved: number;
    unsupported: number;
  };
};
type AssertProofResultsArguments = {
  expected: string[];
  guardedCalls?: ReadonlySet<string>;
  verification: Verification;
};
export type { AssertProofResultsArguments, Verification };
