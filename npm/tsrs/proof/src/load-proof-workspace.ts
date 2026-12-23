import { isAbsolute, relative, resolve, sep } from "node:path";
import ts from "typescript";
import type { ProofProject } from "./options";
import type { ProofWorkspace, WorkspaceSource } from "./proof-workspace.types";

const classifySource = (path: string) => ({
  scope: "project",
  kind: /\.(?:test|spec|fixture)\./.test(path)
    ? ("test" as const)
    : ("production" as const),
});

// Keep module resolution inside the chosen inventory. Ambient and installed
// declarations must not add hidden bindings to the projected contracts.
const loadProofWorkspace = ({
  files,
  rootDir = process.cwd(),
  tsconfig = "tsconfig.json",
  classify = classifySource,
  overrides,
}: ProofProject): ProofWorkspace => {
  const root = resolve(rootDir);
  const known = new Map<string, string>();
  const paths = files
    .map((name) => {
      const absolute = resolve(root, name);
      const path = relative(root, absolute).split(sep).join("/");
      if (
        !path ||
        path === ".." ||
        path.startsWith("../") ||
        isAbsolute(path)
      ) {
        throw new Error("Source outside project root " + name);
      }
      if (known.has(absolute))
        throw new Error("Duplicate workspace source " + path);
      known.set(absolute, path);
      return path;
    })
    .sort(new Intl.Collator("en").compare);
  for (const path of overrides?.keys() ?? []) {
    if (known.get(resolve(root, path)) !== path)
      throw new Error("Unknown override " + path);
  }
  const options =
    tsconfig === false
      ? undefined
      : ts.getParsedCommandLineOfConfigFile(
          resolve(root, tsconfig),
          { noEmit: true },
          {
            ...ts.sys,
            getCurrentDirectory: () => root,
            // Parse compiler options and extends without enumerating unrelated files.
            readDirectory: () => [],
            onUnRecoverableConfigFileDiagnostic: (error) => {
              throw new Error(
                ts.flattenDiagnosticMessageText(error.messageText, "\n"),
              );
            },
          },
        );
  if (!options && tsconfig !== false)
    throw new Error("Missing TypeScript configuration");
  if (options) {
    for (const error of options.errors) {
      // The project's file list is supplied independently of tsconfig globs.
      if (error.code !== 18003 && error.code !== 18002) {
        throw new Error(
          ts.flattenDiagnosticMessageText(error.messageText, "\n"),
        );
      }
    }
  }
  const config: ts.CompilerOptions = options?.options ?? {};
  const compilerOptions: ts.CompilerOptions = {
    ...config,
    target: ts.ScriptTarget.ESNext,
    module: ts.ModuleKind.ESNext,
    moduleResolution: ts.ModuleResolutionKind.Bundler,
    jsx: ts.JsxEmit.Preserve,
    baseUrl: config.baseUrl ?? root,
    types: [],
    noLib: true,
    noEmit: true,
    allowJs: true,
  };
  const host = ts.createCompilerHost(compilerOptions, true);
  host.getCurrentDirectory = () => root;
  host.fileExists = (name) => known.has(resolve(root, name));
  host.readFile = (name) => {
    const absolute = resolve(root, name);
    const path = known.get(absolute);
    return path === undefined
      ? undefined
      : (overrides?.get(path) ?? ts.sys.readFile(absolute));
  };
  const program = ts.createProgram(paths, compilerOptions, host);
  const diagnostics = program.getSyntacticDiagnostics();
  if (diagnostics.length)
    throw new Error(ts.formatDiagnostics(diagnostics, host));
  const describe = (path: string): WorkspaceSource => {
    const source = program.getSourceFile(path);
    if (!source) throw new Error("Missing workspace source " + path);
    const { scope, kind } = classify(path);
    return {
      source,
      path,
      scope,
      kind: source.isDeclarationFile ? "declaration" : kind,
    };
  };
  return {
    program,
    checker: program.getTypeChecker(),
    files: paths.map(describe),
  };
};

export default loadProofWorkspace;
