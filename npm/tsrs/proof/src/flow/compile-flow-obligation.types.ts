import type { Contract, FlowSite, FunctionFlow } from "./flow.types";
type CompileFlowObligationArguments = {
  owner: Pick<FunctionFlow, "id" | "path">;
  site: FlowSite;
  contract: Contract;
  index: number;
  ordinal?: number;
};
export type { CompileFlowObligationArguments };
