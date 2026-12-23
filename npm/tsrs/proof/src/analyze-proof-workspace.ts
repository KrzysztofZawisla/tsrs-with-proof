import collectProofInventory from "./collect-proof-inventory";
import collectFunctionFlows from "./flow/collect-function-flows";
import loadProofWorkspace from "./load-proof-workspace";
import type { ProofProject } from "./options";

/** Project source into scalar and local obligations without invoking the solver. */
const analyzeProofWorkspace = (project: ProofProject) => {
  const workspace = loadProofWorkspace(project);
  const inventory = collectProofInventory(workspace, { allowLocalOnly: true });
  const flows = collectFunctionFlows({
    files: workspace.files,
    checker: workspace.checker,
    inventory,
  });
  return { inventory, flows };
};

export default analyzeProofWorkspace;
