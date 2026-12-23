import type { Clause, Contract, Selection } from "./flow.types";
import type { DescribeFlowContractArguments } from "./describe-flow-contract.types";

// Capture a decision table for review. Verification consumes the checked-in
// table. It must never derive its specification from the current body.
const describeFlowContract = ({
  site,
}: DescribeFlowContractArguments): Contract => {
  if (site.kind === "direct actions" || site.kind === "loop actions") {
    const { tree } = site;
    if (typeof tree !== "object" || !("constant" in tree)) {
      throw new Error("Missing execution region");
    }
    const actions = ["+call", "+write", "+suspend", "+throw"].map((kind) => {
      return tree.terms.filter((term) => {
        return term === kind;
      }).length;
    });
    return [site.kind, [{ actions }]];
  }
  const rows: Clause[] = [];
  const visit = ({ tree, path }: { tree: Selection; path: string[] }): void => {
    if (typeof tree !== "object" || !("test" in tree)) {
      rows.push([tree, ...path]);
      return;
    }
    visit({ tree: tree.yes, path: [...path, "+" + tree.test] });
    visit({ tree: tree.no, path: [...path, "-" + tree.test] });
  };
  visit({ tree: site.tree, path: [] });
  return [site.kind, ...rows];
};
export default describeFlowContract;
