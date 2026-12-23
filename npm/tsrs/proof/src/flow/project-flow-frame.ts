import type { ProjectFlowFrameArguments } from "./project-flow-frame.types";

// Materialize fixed records and tuples in the TSRS subset. Siblings are
// independent observations, so transferring an adjacent argument cannot
// verify merely because the same value was used in a test.
const projectFlowFrame = ({
  frame,
  value,
  parameter,
  type,
}: ProjectFlowFrameArguments): string => {
  const { shape, origins, index } = frame;
  if (!origins.length || index < 0 || index >= origins.length) {
    throw new Error("Missing frame position");
  }
  const types: string[] = [];
  const values: string[] = [];
  for (const [position, origin] of origins.entries()) {
    const current = position === index;
    const prefix = shape === "record" ? "slot" + position + ": " : "";
    types.push(prefix + (current ? type : "number"));
    values.push(
      prefix +
        (current ? value : parameter("other " + position + " " + origin)),
    );
  }
  const wrap = (terms: string[]): string => {
    if (shape === "tuple") {
      return "[" + terms.join(", ") + "]";
    }
    return "{" + terms.join(", ") + "}";
  };
  const read = shape === "tuple" ? "[" + index + "]" : ".slot" + index;
  return (
    "{ const frame: " +
    wrap(types) +
    " = " +
    wrap(values) +
    "; return frame" +
    read +
    "; }"
  );
};
export default projectFlowFrame;
