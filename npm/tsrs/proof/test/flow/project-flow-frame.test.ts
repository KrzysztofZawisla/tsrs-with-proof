import { expect, test } from "vite-plus/test";
import projectFlowFrame from "../../src/flow/project-flow-frame";
const argumentsForFrame = {
  value: "true",
  type: "boolean",
  parameter: (key: string) => {
    return key.startsWith("other 0 ") ? "left" : "right";
  },
};
test("materializes other properties as independent observations", () => {
  const frame = projectFlowFrame({
    ...argumentsForFrame,
    frame: { shape: "record", origins: ["start", "enabled", "end"], index: 1 },
  });
  expect(frame).toContain("{slot0: left, slot1: true, slot2: right}");
  expect(frame).toContain("return frame.slot1;");
});
test("does not shift tuple elements", () => {
  const frame = projectFlowFrame({
    ...argumentsForFrame,
    frame: { shape: "tuple", origins: ["enabled", "data"], index: 0 },
  });
  expect(frame).toContain("[true, right]");
  expect(frame).toContain("return frame[0];");
});
test("rejects indices outside the frame", () => {
  expect(() => {
    projectFlowFrame({
      ...argumentsForFrame,
      frame: { shape: "tuple", origins: ["data"], index: 1 },
    });
  }).toThrow("Missing frame position");
});
