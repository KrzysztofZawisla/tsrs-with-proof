import compileFlowObligation from "./compile-flow-obligation";
import type { Contract, Obligation, Selection } from "./flow.types";
import type {
  PrepareFlowSlicesArguments,
  Region,
} from "./prepare-flow-slices.types";

// Case analysis on one independent observation. Substitute the same Boolean
// on both sides, including repeated uses. Neither side supplies an assumption
// to the solver. Both complementary regions must independently verify.
const prepareFlowSlices = ({
  owner,
  site,
  contract,
  index,
  ordinal,
}: PrepareFlowSlicesArguments): Obligation[] => {
  const units: Obligation[] = [];
  const specialize = ({
    region,
    key,
    positive,
  }: {
    region: Region;
    key: string;
    positive: boolean;
  }): Region => {
    const fixed = (positive ? "+" : "-") + key;
    const incompatible = (positive ? "-" : "+") + key;
    const [kind, ...rows] = region.contract;
    const narrowed: Contract = [kind];
    for (const [target, ...guards] of rows) {
      if (!guards.includes(incompatible)) {
        narrowed.push([
          target,
          ...guards.filter((guard) => {
            return guard !== fixed;
          }),
        ]);
      }
    }
    const replace = (tree: Selection): Selection => {
      if (typeof tree !== "object" || !("test" in tree)) {
        return tree;
      }
      if (tree.test === key) {
        return replace(positive ? tree.yes : tree.no);
      }
      return { test: tree.test, yes: replace(tree.yes), no: replace(tree.no) };
    };
    return {
      contract: narrowed,
      tree: replace(region.tree),
      fixed: [...region.fixed, fixed],
    };
  };
  const visit = (region: Region): void => {
    // Validate the full table before splitting, so specialization cannot
    // hide an invalid guard, overlap, missing alternative or invalid leaf.
    const unit = compileFlowObligation({
      owner,
      site: { ...site, tree: region.tree },
      contract: region.contract,
      index: index + units.length,
      ordinal,
    });
    if (units.length >= 128 || region.fixed.length > 32) {
      throw new Error(
        owner.path +
          " " +
          owner.id +
          " - split the contract into smaller decisions",
      );
    }
    if (unit.tests.length <= 2 && region.contract.length <= 4) {
      if (region.fixed.length) {
        unit.fixed = region.fixed;
      }
      units.push(unit);
      return;
    }
    const { tree } = region;
    const key =
      typeof tree === "object" && "test" in tree ? tree.test : unit.tests[0];
    if (!key) {
      throw new Error("Cannot partition an unconditional contract");
    }
    visit(specialize({ region, key, positive: true }));
    visit(specialize({ region, key, positive: false }));
  };
  visit({ tree: site.tree, contract, fixed: [] });
  return units;
};
export default prepareFlowSlices;
