import { createHash } from "node:crypto";
import ts from "typescript";
import createProofReferenceCheck from "./create-proof-reference-check";
import fingerprintExpression from "./fingerprint-expression";
import getControlExpressions from "./get-control-expressions";
import isDiscardedProofResult from "./is-discarded-proof-result";
import type { ProofModule, WorkspaceSource } from "./proof-workspace.types";

type InspectArguments = {
  file: WorkspaceSource;
  paths: Map<ts.SourceFile, string>;
  checker: ts.TypeChecker;
  bindings: Map<ts.Symbol, string>;
  contracts: string[];
  guarded: ReadonlyMap<ts.Symbol, string>;
  protectedSources: ReadonlyMap<ts.SourceFile, string>;
};

const inspectProofModule = ({
  file,
  paths,
  checker,
  bindings,
  contracts,
  guarded,
  protectedSources,
}: InspectArguments): ProofModule => {
  const { source, path, kind, scope } = file;
  const checkReference =
    guarded.size && kind !== "test" && kind !== "declaration"
      ? createProofReferenceCheck({ file, checker, guarded, protectedSources })
      : undefined;
  let functions = 0;
  let decisions = 0;
  const imports = new Set<string>();
  const guards = createHash("sha256");
  const calls: Record<string, number> = Object.create(null);
  const discardedCalls = new Set<string>();
  const owners = new WeakMap<ts.Node, string>();
  // A guard can stay identical while a return, fallback or side effect changes.
  // Cache its enclosing function (or top-level statement) once for all decisions.
  const ownerFingerprint = (node: ts.Node): string => {
    let owner = node;
    while (
      owner.parent &&
      !ts.isSourceFile(owner.parent) &&
      !ts.isFunctionLike(owner)
    ) {
      owner = owner.parent;
    }
    const cached = owners.get(owner);
    if (cached !== undefined) {
      return cached;
    }
    const value = fingerprintExpression(owner);
    owners.set(owner, value);
    return value;
  };
  const fingerprints = new Map<string, ReturnType<typeof createHash>>();
  const trackImport = (specifier: ts.Node): void => {
    const dependency = checker
      .getSymbolAtLocation(specifier)
      ?.declarations?.[0]?.getSourceFile();
    const target = dependency && paths.get(dependency);
    if (target) {
      imports.add(target);
    }
  };
  const trackCall = (call: ts.CallExpression): void => {
    if (
      call.expression.kind === ts.SyntaxKind.ImportKeyword &&
      call.arguments[0]
    ) {
      trackImport(call.arguments[0]);
    }
    const called = checker.getSymbolAtLocation(call.expression);
    if (!called) {
      return;
    }
    const resolved =
      called.flags & ts.SymbolFlags.Alias
        ? checker.getAliasedSymbol(called)
        : called;
    const name = bindings.get(resolved);
    if (!name) {
      return;
    }
    calls[name] = (calls[name] ?? 0) + 1;
    if (isDiscardedProofResult({ call, checker })) {
      discardedCalls.add(name);
    }
    const digest = fingerprints.get(name) ?? createHash("sha256");
    // Include a negation, comparison, or destructured assignment as well as arguments.
    let use: ts.Node = call;
    while (ts.isExpression(use.parent) && !ts.isFunctionLike(use.parent)) {
      use = use.parent;
    }
    if (ts.isVariableDeclaration(use.parent)) {
      use = use.parent;
    }
    // An expression statement discards the result. A return, assignment,
    // condition or argument consumes it. Keep this distinction in the baseline.
    digest.update(
      JSON.stringify([
        use.parent.kind,
        fingerprintExpression(use),
        ownerFingerprint(call),
      ]),
    );
    fingerprints.set(name, digest);
  };
  const trackDependency = (node: ts.Node): void => {
    if (
      ts.isImportDeclaration(node) &&
      node.importClause?.phaseModifier !== ts.SyntaxKind.TypeKeyword
    ) {
      const named = node.importClause?.namedBindings;
      const onlyTypes =
        named &&
        ts.isNamedImports(named) &&
        named.elements.length > 0 &&
        named.elements.every((item) => {
          return item.isTypeOnly;
        });
      if (!onlyTypes || node.importClause?.name) {
        trackImport(node.moduleSpecifier);
      }
    }
    if (
      ts.isExportDeclaration(node) &&
      node.moduleSpecifier &&
      !node.isTypeOnly &&
      !(
        node.exportClause &&
        ts.isNamedExports(node.exportClause) &&
        node.exportClause.elements.length > 0 &&
        node.exportClause.elements.every((item) => {
          return item.isTypeOnly;
        })
      )
    ) {
      trackImport(node.moduleSpecifier);
    }
    if (ts.isCallExpression(node)) {
      trackCall(node);
    }
  };
  const visit = (node: ts.Node): void => {
    if (ts.isTypeNode(node)) {
      return;
    }
    if (ts.isFunctionLike(node) && "body" in node && node.body) {
      functions++;
    }
    const check = getControlExpressions(node);
    if (check) {
      decisions++;
      guards.update(
        JSON.stringify([
          check.label,
          ownerFingerprint(node),
          check.expressions.map(fingerprintExpression),
        ]),
      );
    }
    checkReference?.(node);
    trackDependency(node);
    ts.forEachChild(node, visit);
  };
  if (kind !== "declaration") {
    visit(source);
  }
  const callFingerprints = Object.fromEntries(
    [...fingerprints].map(([name, digest]) => {
      return [name, digest.digest("hex")];
    }),
  );
  return {
    path,
    kind,
    scope,
    decisions,
    functions,
    contracts,
    calls,
    callFingerprints,
    discardedCalls: [...discardedCalls].sort(new Intl.Collator("en").compare),
    guardFingerprint: guards.digest("hex"),
    imports: [...imports].sort(new Intl.Collator("en").compare),
  };
};
export default inspectProofModule;
