import ts from "typescript";
import type { ProofKind, ProofWorkspace } from "../src/proof-workspace.types";

const fixture = (sources: Record<string, string>): ProofWorkspace => {
  const options: ts.CompilerOptions = {
    target: ts.ScriptTarget.ESNext,
    module: ts.ModuleKind.ESNext,
    moduleResolution: ts.ModuleResolutionKind.Bundler,
    noLib: true,
    types: [],
    jsx: ts.JsxEmit.Preserve,
  };
  const host = ts.createCompilerHost(options, true);
  host.getCurrentDirectory = () => {
    return "/";
  };
  host.directoryExists = () => {
    return true;
  };
  host.readFile = (path) => {
    return sources[path];
  };
  host.fileExists = (path) => {
    return Object.hasOwn(sources, path);
  };
  host.getSourceFile = (path) => {
    return sources[path] === undefined
      ? undefined
      : ts.createSourceFile(
          path,
          sources[path],
          ts.ScriptTarget.ESNext,
          true,
          ts.ScriptKind.TSX,
        );
  };
  const program = ts.createProgram(Object.keys(sources), options, host);
  const files = program.getSourceFiles().map((source) => {
    const kind: ProofKind = source.fileName.endsWith(".test.tsx")
      ? "test"
      : "production";
    return { source, scope: "fixture", path: source.fileName, kind };
  });
  return { files, program, checker: program.getTypeChecker() };
};

export default fixture;
