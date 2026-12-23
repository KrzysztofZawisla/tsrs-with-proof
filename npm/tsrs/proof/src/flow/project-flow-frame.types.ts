import type { Frame } from "./flow.types";
type ProjectFlowFrameArguments = {
  frame: Frame;
  value: string;
  type: string;
  parameter: (key: string) => string;
};
export type { ProjectFlowFrameArguments };
