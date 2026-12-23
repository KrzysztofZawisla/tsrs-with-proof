import type { ProofUnit } from "./proof-workspace.types";
type Failure = {
  name: string;
  status: string;
  span: { line: number };
  obligations: {
    name?: string;
    proved: boolean;
    goal: string;
    clause_span?: { line: number } | null;
  }[];
};
type FailureArguments = { output: string; units: ProofUnit[] };

const describeProofFailure = ({ output, units }: FailureArguments): string => {
  try {
    const result = JSON.parse(output) as { report: { functions: Failure[] } };
    const messages: string[] = [];
    for (const entry of result.report.functions) {
      if (entry.status === "Verified") {
        continue;
      }
      const source = units.find((unit) => {
        return unit.name === entry.name;
      });
      if (!source) {
        continue;
      }
      const failures = entry.obligations.filter((item) => {
        return item.proved === false;
      });
      const failed =
        failures.find((item) => {
          return item.name === "call-requires";
        }) ?? failures[0];
      const line =
        failed?.name === "call-requires" && source.call
          ? source.call.line
          : source.line +
            (failed?.clause_span?.line ?? entry.span.line) -
            entry.span.line;
      messages.push(
        `${source.path}(${line}) - ${entry.name} ${entry.status}: ${failed?.goal ?? "check the solver diagnostic"}`,
      );
    }
    return (
      messages.join("\n") || "TSRS rejected the project or the approved API"
    );
  } catch {
    return "Missing or invalid TSRS report. " + output.slice(0, 320);
  }
};
export default describeProofFailure;
