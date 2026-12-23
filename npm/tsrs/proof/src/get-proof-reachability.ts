import type { ProofModule } from "./proof-workspace.types";

type Dependency = { path: string; distance: number };

// Traverse importers in breadth-first order. The shortest distance to a
// policy is a dependency metric. It is never a proof of the caller.
const getProofReachability = (modules: ProofModule[]): Map<string, number> => {
  const importers = new Map<string, Set<string>>();
  const queue: Dependency[] = [];
  for (const module of modules) {
    if (module.kind === "declaration" || module.kind === "test") {
      continue;
    }
    if (module.contracts.length || Object.keys(module.calls).length) {
      queue.push({
        path: module.path,
        distance: module.contracts.length ? 0 : 1,
      });
    }
    for (const target of module.imports) {
      const paths = importers.get(target) ?? new Set<string>();
      paths.add(module.path);
      importers.set(target, paths);
    }
  }
  const distances = new Map<string, number>();
  for (const { path, distance } of queue) {
    if ((distances.get(path) ?? Infinity) <= distance) {
      continue;
    }
    distances.set(path, distance);
    for (const importer of importers.get(path) ?? []) {
      queue.push({ path: importer, distance: distance + 1 });
    }
  }
  return distances;
};
export default getProofReachability;
