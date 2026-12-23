import type { RuntimeSamples } from "./options";
import type { ReplayPolicy } from "./proof-workspace.types";
type GetProofSamplesArguments = {
  policy: ReplayPolicy;
  extraSamples?: RuntimeSamples;
  constants: ReadonlySet<number | string>;
};
export type { GetProofSamplesArguments };
