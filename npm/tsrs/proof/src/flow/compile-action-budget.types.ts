import type { FlowSite, FunctionFlow, Rule } from "./flow.types";
type CompileActionBudgetArguments = {
  owner: Pick<FunctionFlow, "path" | "id">;
  site: FlowSite;
  contract: Rule;
  index: number;
};
export type { CompileActionBudgetArguments };
