import { writeFileSync } from "node:fs";
import { runSolver } from "../solver";
import { join } from "node:path";
import assertProofResults from "../assert-proof-results";
import type { Verification } from "../assert-proof-results.types";
import type { RunFlowBatchArguments } from "./run-flow-batch.types";

const runFlowBatch = ({
  units,
  limits,
  directory,
  failurePath = join(directory, "proofs.failure.log"),
}: RunFlowBatchArguments): Verification => {
  const file = join(directory, "local.ts");
  writeFileSync(
    file,
    units
      .map(({ input }) => {
        return input;
      })
      .join("\n\n") + "\n",
  );
  const run = runSolver({ directory, input: file, limits });
  let result: Verification | undefined;
  try {
    if (run.error) {
      throw run.error;
    }
    result = JSON.parse(run.stdout) as Verification;
    if (run.status !== 0) {
      throw new Error("TSRS rejected the local contracts");
    }
    assertProofResults({
      expected: units.map(({ name }) => {
        return name;
      }),
      verification: result,
    });
    return result;
  } catch (error) {
    const failed = new Set(
      result?.report?.functions
        ?.filter((item) => {
          return (
            item.status !== "Verified" ||
            !item.obligations?.length ||
            item.obligations.some((goal) => {
              return goal.proved !== true;
            })
          );
        })
        .map(({ name }) => {
          return name;
        }),
    );
    const entries = failed.size
      ? units.filter(({ name }) => {
          return failed.has(name);
        })
      : units;
    const details = entries.map(
      ({ path, id, line, kind, ordinal, name, input, ports, tests, fixed }) => {
        return (
          path +
          "(" +
          line +
          ") " +
          id +
          " / " +
          kind +
          " #" +
          ordinal +
          " [" +
          name +
          "]\n" +
          input +
          "\n" +
          JSON.stringify({ ports, tests, fixed })
        );
      },
    );
    writeFileSync(
      failurePath,
      details.join("\n\n") +
        "\n" +
        (run.stderr ?? "") +
        "\n" +
        (run.stdout ?? ""),
    );
    throw new Error(
      String(error) +
        "\n" +
        details.slice(0, 3).join("\n") +
        "\nSee " +
        failurePath,
      { cause: error },
    );
  }
};
export default runFlowBatch;
