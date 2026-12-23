import type { CompileFlowObligationArguments } from "./compile-flow-obligation.types";
import type { Contract, Selection } from "./flow.types";
type PrepareFlowSlicesArguments = CompileFlowObligationArguments;
type Region = { tree: Selection; contract: Contract; fixed: string[] };
export type { PrepareFlowSlicesArguments, Region };
