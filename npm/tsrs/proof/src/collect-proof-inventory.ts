import ts from "typescript";
import countContractClauses from "./count-contract-clauses";
import inspectProofModule from "./inspect-proof-module";
import projectContract from "./project-contract";
import type {
  ProofInventory,
  ProofUnit,
  ProofWorkspace,
  WorkspaceSource,
} from "./proof-workspace.types";

const annotation =
  /^[ \t]*\/\/[ \t]*@(?:requires|ensures|total|assume|trusted|signals|invariant|decreases)\b/gm;

const collectProofInventory = (
  { checker, files }: ProofWorkspace,
  { allowLocalOnly = false } = {},
): ProofInventory => {
  const units: ProofUnit[] = [];
  const names = new Set<string>();
  const bindings = new Map<ts.Symbol, string>();
  const paths = new Map(
    files.map((file) => {
      return [file.source, file.path];
    }),
  );
  const discover = ({ source, path, kind }: WorkspaceSource): void => {
    if (kind === "test" || kind === "declaration") {
      return;
    }
    const expected = countContractClauses({ source, path });
    if (!expected) {
      return;
    }
    let consumed = 0;
    for (const statement of source.statements) {
      const trivia = source.text
        .slice(statement.getFullStart(), statement.getStart(source))
        .trim();
      const index = trivia.search(annotation);
      if (index === -1) {
        continue;
      }
      const contract = trivia
        .slice(index)
        .split(/\r?\n/)
        .map((c) => {
          return c.trim();
        })
        .join("\n");
      consumed += contract.match(annotation)?.length ?? 0;
      const unit = projectContract({
        source,
        path,
        statement,
        checker,
        contract,
      });
      if (names.has(unit.name)) {
        throw new Error("Duplicate proof name " + unit.name + " in " + path);
      }
      names.add(unit.name);
      bindings.set(unit.symbol, unit.name);
      units.push(unit);
    }
    if (consumed !== expected) {
      throw new Error("Orphaned or nested contract in " + path);
    }
  };
  for (const file of files) {
    discover(file);
  }
  if (!allowLocalOnly && !units.length) {
    throw new Error("No contracts found in the repository");
  }
  const targets = new Map(
    units.map((unit) => {
      return [unit.symbol, unit];
    }),
  );
  for (const caller of units) {
    const { call } = caller;
    if (!call) {
      continue;
    }
    const target = targets.get(call.target);
    if (
      !target ||
      target.call ||
      target.name !== call.name ||
      target.optionsSignature !== call.signature ||
      !target.hasPrecondition ||
      caller.hasPrecondition
    ) {
      throw new Error(
        caller.path +
          "(" +
          call.line +
          ") - Expected matching parameters and a verified leaf with a precondition for " +
          call.name,
      );
    }
  }
  const guarded = new Map<ts.Symbol, string>();
  const protectedSources = new Map<ts.SourceFile, string>();
  for (const unit of units) {
    if (unit.hasPrecondition && unit.symbol.valueDeclaration) {
      guarded.set(unit.symbol, unit.name);
      protectedSources.set(
        unit.symbol.valueDeclaration.getSourceFile(),
        unit.name,
      );
    }
  }
  const modules = files.map((file) => {
    const contracts = units
      .filter((unit) => {
        return unit.path === file.path;
      })
      .map((unit) => {
        return unit.name;
      });
    return inspectProofModule({
      file,
      paths,
      checker,
      bindings,
      contracts,
      guarded,
      protectedSources,
    });
  });
  const checkDirectCalls = (unit: ProofUnit): void => {
    if (!unit.hasPrecondition) {
      return;
    }
    for (const module of modules) {
      if (
        module.kind === "test" ||
        module.kind === "declaration" ||
        !module.calls[unit.name]
      ) {
        continue;
      }
      const verified = units.filter((caller) => {
        return (
          caller.path === module.path && caller.call?.target === unit.symbol
        );
      });
      if (verified.length !== module.calls[unit.name]) {
        throw new Error(
          "Unverified direct precondition at " +
            module.path +
            " for " +
            unit.name,
        );
      }
    }
  };
  for (const unit of units) {
    checkDirectCalls(unit);
  }
  return { units, modules };
};
export default collectProofInventory;
