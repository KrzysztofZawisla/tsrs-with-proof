use tsrs_proof::compiler::{
    ProofCompilerOptions, check_source, check_source_with_options, emit_js, emit_js_with_options,
};
use tsrs_proof::js::emit_ts;
use tsrs_proof::lower::lower_source;
use tsrs_proof::vc::Mode;
use tsrs_proof::vc::{FunctionStatus, certificate_for_function, replay_certificate};
use tsrs_proof::verify::{
    ProjectFile, emit_project_js, verify_project, verify_project_outcome,
    verify_project_with_program, verify_source, verify_source_with_options,
};

const BASIC: &str = include_str!("../fixtures/basic.ts");
const ASYNC: &str = include_str!("../fixtures/async.ts");
const FOROF: &str = include_str!("../fixtures/forof.ts");

#[test]
fn normal_checker_accepts_a_valid_function() {
    let source = "function add(a: number, b: number): number { return a + b; }\n";
    let diagnostics = check_source("add.ts", source).expect("check source");
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
}

#[test]
fn normal_checker_reports_a_type_error() {
    let source = "function add(a: number, b: number): number { return \"x\"; }\n";
    let diagnostics = check_source("add.ts", source).expect("check source");
    assert!(diagnostics.iter().any(|diagnostic| diagnostic.contains("TS2322")), "{diagnostics:?}");
}

#[test]
fn normal_checker_accepts_the_proof_fixtures() {
    for (name, source) in [("basic.ts", BASIC), ("async.ts", ASYNC), ("forof.ts", FOROF)] {
        let diagnostics = check_source(name, source).expect("check fixture");
        assert!(diagnostics.is_empty(), "{name}: {diagnostics:#?}");
    }
}

#[test]
fn normal_emitter_emits_javascript() {
    let source = "function add(a: number, b: number): number { return a + b; }\n";
    let javascript = emit_js("add.ts", source).expect("emit JavaScript");
    assert!(javascript.contains("function add(a, b)"), "{javascript}");
    assert!(javascript.contains("return a + b;"), "{javascript}");
}

#[test]
fn instrumented_typescript_goes_through_the_normal_emitter() {
    let source = "// @requires x >= 0\n// @ensures result >= 0\n// @total\nfunction abs(x: number): number { if (x < 0) { return -x; } return x; }\n";
    let program = lower_source("abs.ts", source).expect("lower");
    let typescript = emit_ts(&program).expect("emit TypeScript");
    assert!(typescript.contains("function abs(x: number): number"), "{typescript}");
    assert!(typescript.contains("precondition failed in abs"), "{typescript}");
    let javascript = emit_js("abs.ts", &typescript).expect("emit JavaScript");
    assert!(javascript.contains("function abs(x)"), "{javascript}");
    assert!(javascript.contains("precondition failed in abs"), "{javascript}");
    assert!(javascript.contains("postcondition failed in abs"), "{javascript}");
}

#[test]
fn basic_instrumented_typescript_checks() {
    let program = lower_source("basic.ts", BASIC).expect("lower basic");
    let typescript = emit_ts(&program).expect("emit TypeScript");
    let diagnostics = check_source("basic.ts", &typescript).expect("check TypeScript");
    assert!(diagnostics.is_empty(), "{diagnostics:#?}");
}

#[test]
fn async_instrumented_typescript_checks() {
    let program = lower_source("async.ts", ASYNC).expect("lower async");
    let typescript = emit_ts(&program).expect("emit TypeScript");
    let diagnostics = check_source("async.ts", &typescript).expect("check TypeScript");
    assert!(diagnostics.is_empty(), "{diagnostics:#?}");
}

#[test]
fn basic_instrumented_typescript_emits_javascript() {
    let program = lower_source("basic.ts", BASIC).expect("lower basic");
    let typescript = emit_ts(&program).expect("emit TypeScript");
    let javascript = emit_js("basic.ts", &typescript).expect("emit JavaScript");
    assert!(javascript.contains("function abs(x)"), "{javascript}");
    assert!(javascript.contains("precondition failed in abs"), "{javascript}");
    assert!(javascript.contains("postcondition failed in abs"), "{javascript}");
    assert!(javascript.contains("function __div(a, b)"), "{javascript}");
    assert!(javascript.contains("loop invariant failed at entry in sum"), "{javascript}");
}

#[test]
fn async_instrumented_typescript_emits_javascript() {
    let program = lower_source("async.ts", ASYNC).expect("lower async");
    let typescript = emit_ts(&program).expect("emit TypeScript");
    let javascript = emit_js("async.ts", &typescript).expect("emit JavaScript");
    assert!(javascript.contains("async function increment(x)"), "{javascript}");
    assert!(javascript.contains("for await (let item of items)"), "{javascript}");
    assert!(javascript.contains("(await x)"), "{javascript}");
}

#[test]
fn checked_verification_rejects_type_errors() {
    let source = "function f(): number { return \"x\"; }\n";
    let error =
        verify_source("bad.ts", source, Mode::Gradual).expect_err("type error should be rejected");
    assert!(error.contains("TS2322"), "{error}");
}

#[test]
fn checked_verification_accepts_valid_source() {
    let source = "// @ensures result >= 0\n// @total\nfunction abs(x: number): number { if (x < 0) { return -x; } return x; }\n";
    let report = verify_source("abs.ts", source, Mode::Strict).expect("verify valid source");
    assert_eq!(report.verified_count(), 1);
}

#[test]
fn public_verification_rejects_removed_async_shorthand() {
    let source = "async function f(): number { return 1; }\n";
    let error = verify_source("bad.ts", source, Mode::Gradual)
        .expect_err("shorthand async return type should be rejected");
    assert!(error.contains("TS1064"), "{error}");
}

#[test]
fn public_verification_rejects_typed_for_of_binding() {
    let source = "function f(): number { let a = [1]; for (const x: number of a) { } return 0; }\n";
    let error = verify_source("bad.ts", source, Mode::Gradual)
        .expect_err("typed for-of loop variable should be rejected");
    assert!(error.contains("TS2483"), "{error}");
}

#[test]
fn public_verification_rejects_zero_argument_split() {
    let source =
        "function f(): number { let s = \"abc\"; let parts = s.split(); return parts.length; }\n";
    let error = verify_source("bad.ts", source, Mode::Gradual)
        .expect_err("split without a separator should be rejected");
    assert!(error.contains("TS2554"), "{error}");
}

#[test]
fn direct_lowering_rejects_removed_prototype_extensions() {
    for source in [
        "async function f(): number { return 1; }\n",
        "function f(): number { let a = [1]; for (const x: number of a) { } return 0; }\n",
    ] {
        assert!(lower_source("bad.ts", source).is_err(), "{source}");
    }
}

#[test]
fn export_modifier_is_preserved() {
    let source = "export function f(): number { return 1; }\nexport async function g(): Promise<number> { return 2; }\n";
    let program = lower_source("export.ts", source).expect("lower");
    let typescript = emit_ts(&program).expect("emit TypeScript");
    assert!(typescript.contains("export function f(): number"), "{typescript}");
    assert!(typescript.contains("export async function g(): Promise<number>"), "{typescript}");
    let javascript = emit_js("export.ts", &typescript).expect("emit JavaScript");
    assert!(javascript.contains("export function f()"), "{javascript}");
    assert!(javascript.contains("export async function g()"), "{javascript}");
}

#[test]
fn default_export_is_preserved_and_instrumented() {
    let source = "// @verified\n// @ensures result == 1\nexport default function f(): number { return 1; }\n";
    let report =
        verify_source("default.ts", source, Mode::Strict).expect("default exports should verify");
    assert!(!report.has_failures(), "{:?}", report.functions);
    let program = lower_source("default.ts", source).expect("default exports should lower");
    let typescript = emit_ts(&program).expect("default exports should emit TypeScript");
    assert!(typescript.contains("export default function f(): number"), "{typescript}");
    let diagnostics =
        check_source("default.ts", &typescript).expect("default TypeScript should check");
    assert!(diagnostics.is_empty(), "{diagnostics:#?}");
    let javascript = emit_js("default.ts", &typescript).expect("default TypeScript should emit");
    assert!(javascript.contains("export default function f()"), "{javascript}");
    let async_source =
        "// @verified\nexport default async function g(): Promise<number> { return 2; }\n";
    let report = verify_source("default.ts", async_source, Mode::Strict)
        .expect("async default export should verify");
    assert!(!report.has_failures(), "{:?}", report.functions);
    let program = lower_source("default.ts", async_source).expect("async default should lower");
    let typescript = emit_ts(&program).expect("async default should emit TypeScript");
    assert!(typescript.contains("export default async function g()"), "{typescript}");
    let diagnostics =
        check_source("default.ts", &typescript).expect("async default TypeScript should check");
    assert!(diagnostics.is_empty(), "{diagnostics:#?}");
    let javascript =
        emit_js("default.ts", &typescript).expect("async default TypeScript should emit");
    assert!(javascript.contains("export default async function g()"), "{javascript}");
}

#[test]
fn invalid_default_exports_are_rejected() {
    let multiple = "export default function f(): number { return 1; }\nexport default function g(): number { return 2; }\n";
    let error = lower_source("bad.ts", multiple).expect_err("multiple defaults should fail");
    assert!(error.contains("multiple default exports"), "{error}");
    let anonymous = "export default function (): number { return 1; }\n";
    let error = lower_source("bad.ts", anonymous).expect_err("anonymous default should fail");
    assert!(error.contains("anonymous functions"), "{error}");
}

#[test]
fn for_of_let_binding_instrumented_typescript_checks() {
    let source = "// @verified\nfunction f(): number { let xs = [1]; let n = 0; for (let x of xs) { x = x + 1; n = n + x; } return n; }\n";
    let program = lower_source("forlet.ts", source).expect("for-of source should lower");
    let typescript = emit_ts(&program).expect("for-of source should emit TypeScript");
    let diagnostics =
        check_source("forlet.ts", &typescript).expect("for-of TypeScript should check");
    assert!(diagnostics.is_empty(), "{diagnostics:#?}");
}

#[test]
fn public_verification_supports_string_parameters_and_returns() {
    let source = "// @verified\nfunction id(s: string): string { return s; }\n// @verified\nfunction literal(): string { return \"abc\"; }\n// @verified\nasync function asyncId(s: string): Promise<string> { return s; }\n// @verified\n// @ensures result == 1\nfunction count(s: string): number { return 1; }\n// @verified\nfunction caller(): number { let s = id(\"a\"); let t = id(s); return 1; }\n// @verified\n// @ensures true\nfunction withEnsures(s: string): string { return s; }\n// @verified\n// @ensures true\nasync function asyncWithEnsures(s: string): Promise<string> { return s; }\n";
    let report = verify_source("string.ts", source, Mode::Strict)
        .expect("string parameters and returns should verify");
    assert!(!report.has_failures(), "{:?}", report.functions);
    assert_eq!(report.verified_count(), 7);
    let program = lower_source("string.ts", source).expect("string source should lower");
    let typescript = emit_ts(&program).expect("string source should emit TypeScript");
    let diagnostics =
        check_source("string.ts", &typescript).expect("string TypeScript should check");
    assert!(diagnostics.is_empty(), "{diagnostics:#?}");
    let javascript = emit_js("string.ts", &typescript).expect("string TypeScript should emit");
    assert!(javascript.contains("function id(s)"), "{javascript}");
    assert!(javascript.contains("function count(s)"), "{javascript}");
}

#[test]
fn diagnostics_use_utf16_columns() {
    let source = "function f(): number { let s = \"😀\"; return \"x\"; }\n";
    let diagnostics = check_source("emoji.ts", source).expect("check source");
    assert!(
        diagnostics.iter().any(|diagnostic| diagnostic.contains("(1,38): error TS2322")),
        "{diagnostics:?}"
    );
    assert!(diagnostics.iter().all(|diagnostic| !diagnostic.contains("(1,40)")), "{diagnostics:?}");
    let bom_source = format!("\u{FEFF}{source}");
    let diagnostics = check_source("bom.ts", &bom_source).expect("check BOM source");
    assert!(
        diagnostics.iter().any(|diagnostic| diagnostic.contains("(1,38): error TS2322")),
        "{diagnostics:?}"
    );
}

#[test]
fn compiler_options_select_strictness_target_module_and_lib() {
    let untyped = "function f(x) { return x; }\n";
    let strict = check_source_with_options("strict.ts", untyped, &ProofCompilerOptions::default())
        .expect("strict check should run");
    assert!(!strict.is_empty(), "strict mode should report implicit any");
    let relaxed = ProofCompilerOptions { strict: false, ..Default::default() };
    let diagnostics = check_source_with_options("relaxed.ts", untyped, &relaxed)
        .expect("relaxed check should run");
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    let invalid =
        ProofCompilerOptions { target: "not-a-real-target".to_owned(), ..Default::default() };
    let error =
        check_source_with_options("invalid.ts", "function f(): number { return 1; }\n", &invalid)
            .expect_err("invalid target should be rejected by options parsing");
    assert!(error.contains("unknown proof compiler target"), "{error}");
    let selected = ProofCompilerOptions {
        target: "es2020".to_owned(),
        module: "es2020".to_owned(),
        lib: vec!["es2020".to_owned()],
        ..Default::default()
    };
    let source = "// @verified\n// @ensures result == 1\nexport default function f(): number { return 1; }\n";
    let report = verify_source_with_options("selected.ts", source, Mode::Gradual, &selected)
        .expect("selected options should verify");
    assert!(!report.has_failures(), "{}", tsrs_proof::verify::format_report(&report));
    let javascript = emit_js_with_options(
        "selected.ts",
        "export default function f(): number { return 1; }\n",
        &selected,
    )
    .expect("selected options should emit");
    assert!(javascript.contains("export default"), "{javascript}");
}

#[test]
fn project_relative_paths_are_supported_and_validated() {
    let source = "// @verified\n// @ensures result == 1\nfunction f(): number { return 1; }\n";
    let options =
        ProofCompilerOptions { file_path: "src/nested/app.ts".to_owned(), ..Default::default() };
    let diagnostics = check_source_with_options("src/nested/app.ts", source, &options)
        .expect("nested project path should check");
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    let report = verify_source_with_options("src/nested/app.ts", source, Mode::Gradual, &options)
        .expect("nested project path should verify");
    assert!(!report.has_failures(), "{}", tsrs_proof::verify::format_report(&report));
    for bad in
        ["../escape.ts", "/absolute.ts", "nested/../escape.ts", "a\\b.ts", "tsconfig.json", ""]
    {
        let options = ProofCompilerOptions { file_path: bad.to_owned(), ..Default::default() };
        let error = check_source_with_options("bad.ts", source, &options)
            .expect_err("unsafe project path should be rejected");
        assert!(error.contains("project-relative path"), "{bad:?}: {error}");
    }
}

#[test]
fn instrumented_typescript_uses_the_selected_compiler_options() {
    let source = "// @verified\n// @ensures result == 1\nfunction f(): number { return 1; }\n";
    let program = lower_source("instrument.ts", source).expect("source should lower");
    let typescript = emit_ts(&program).expect("instrumented source should emit");
    let options = ProofCompilerOptions {
        target: "es2020".to_owned(),
        module: "es2020".to_owned(),
        lib: vec!["es2020".to_owned()],
        ..Default::default()
    };
    let diagnostics = check_source_with_options("instrument.ts", &typescript, &options)
        .expect("instrumented check should run");
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    let javascript = emit_js_with_options("instrument.ts", &typescript, &options)
        .expect("instrumented source should emit with selected options");
    assert!(javascript.contains("postcondition failed in f"), "{javascript}");
}

#[test]
fn literal_default_parameters_verify_and_emit_in_wrappers() {
    let source = "// @verified\n// @ensures result == old(x)\nfunction f(x: number = 2): number { return x; }\n// @verified\n// @ensures result == 2\nfunction g(): number { return f(); }\n";
    let report = verify_source("defaults.ts", source, Mode::Gradual)
        .expect("literal default parameters should verify");
    assert!(!report.has_failures(), "{}", tsrs_proof::verify::format_report(&report));
    let program = lower_source("defaults.ts", source).expect("source should lower");
    let typescript = emit_ts(&program).expect("instrumented source should emit");
    assert!(typescript.contains("x: number = 2"), "{typescript}");
    let diagnostics =
        check_source_with_options("defaults.ts", &typescript, &ProofCompilerOptions::default())
            .expect("instrumented check should run");
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    let javascript =
        emit_js("defaults.ts", &typescript).expect("instrumented source should emit JS");
    assert!(javascript.contains("x = 2"), "{javascript}");
}

fn project_file(path: &str, source: &str) -> ProjectFile {
    ProjectFile { path: path.to_owned(), source: source.to_owned() }
}

#[test]
fn project_named_imports_aliases_and_reexports_verify() {
    let files = [
        project_file(
            "lib/base.ts",
            "// @verified\n// @ensures result == 1\nexport function one(): number { return 1; }\n// @verified\n// @ensures result == 2\nexport function two(): number { return one() + 1; }\n",
        ),
        project_file("lib/reexport.ts", "export { one as uno, two as duo } from \"./base\";\n"),
        project_file(
            "lib/alias.ts",
            "export { uno as single, duo as double } from \"./reexport\";\n",
        ),
        project_file(
            "entry.ts",
            "import { single as f1, double as f2 } from \"./lib/alias\";\n// @verified\n// @ensures result == 2\nexport function main(): number { return f1() + f2() - f1(); }\n",
        ),
    ];
    let (program, report) = verify_project_with_program(
        &files,
        "entry.ts",
        Mode::Gradual,
        &ProofCompilerOptions::default(),
    )
    .expect("module project should verify");
    assert!(!report.has_failures(), "{}", tsrs_proof::verify::format_report(&report));
    let main = program.functions.iter().find(|function| function.name == "main").expect("main");
    assert_eq!(main.body.len(), 1, "{:?}", main.body);
    assert_eq!(report.functions.len(), 3);
}

#[test]
fn project_default_exports_and_duplicate_local_names_work() {
    let files = [
        project_file(
            "a.ts",
            "// @verified\n// @ensures result == 1\nexport function helper(): number { return 1; }\n",
        ),
        project_file(
            "b.ts",
            "// @verified\n// @ensures result == 2\nexport function helper(): number { return 2; }\n",
        ),
        project_file(
            "default.ts",
            "// @verified\n// @ensures result == 3\nexport default function three(): number { return 3; }\n",
        ),
        project_file(
            "entry.ts",
            "import { helper as left } from \"./a\";\nimport { helper as right } from \"./b\";\nimport three from \"./default\";\n// @verified\n// @ensures result == 6\nexport function main(): number { return left() + right() + three(); }\n",
        ),
    ];
    let (program, report) = verify_project_with_program(
        &files,
        "entry.ts",
        Mode::Gradual,
        &ProofCompilerOptions::default(),
    )
    .expect("duplicate names default export should verify");
    assert!(!report.has_failures(), "{}", tsrs_proof::verify::format_report(&report));
    let mut names: Vec<_> =
        program.functions.iter().map(|function| function.name.as_str()).collect();
    names.sort_unstable();
    assert_eq!(names, ["helper", "helper_0", "main", "three"]);
}

#[test]
fn project_import_cycle_without_call_cycle_verifies_and_recursive_cycle_fails() {
    let acyclic = [
        project_file(
            "a.ts",
            "import { y } from \"./b\";\n// @verified\n// @ensures result == 1\nexport function x(): number { return 1; }\n",
        ),
        project_file(
            "b.ts",
            "import { x } from \"./a\";\n// @verified\n// @ensures result == 1\nexport function y(): number { return x(); }\n",
        ),
        project_file("entry.ts", "export { x } from \"./a\";\n"),
    ];
    let report =
        verify_project(&acyclic, "entry.ts", Mode::Gradual, &ProofCompilerOptions::default())
            .expect("module cycle without call cycle should verify");
    assert!(!report.has_failures(), "{}", tsrs_proof::verify::format_report(&report));

    let recursive = [
        project_file(
            "a.ts",
            "import { b } from \"./b\";\n// @verified\nexport function a(): number { return b(); }\n",
        ),
        project_file(
            "b.ts",
            "import { a } from \"./a\";\n// @verified\nexport function b(): number { return a(); }\n",
        ),
        project_file("entry.ts", "export { a } from \"./a\";\n"),
    ];
    let report =
        verify_project(&recursive, "entry.ts", Mode::Gradual, &ProofCompilerOptions::default())
            .expect("recursive module program should lower");
    assert!(report.has_failures(), "mutual recursion must fail verification");
    assert!(
        report.functions.iter().any(|function| function
            .errors
            .iter()
            .any(|error| error.to_lowercase().contains("recursive"))),
        "{:?}",
        report.functions
    );
}

#[test]
fn project_reimport_cycle_and_bad_modules_are_rejected() {
    let cycle = [
        project_file("a.ts", "export { f } from \"./b\";\n"),
        project_file("b.ts", "export { f } from \"./a\";\n"),
        project_file("entry.ts", "import { f } from \"./a\";\n"),
    ];
    let error = verify_project(&cycle, "entry.ts", Mode::Gradual, &ProofCompilerOptions::default())
        .expect_err("re-export cycle should fail");
    assert!(error.contains("cyclic re-export") || error.contains("Circular definition"), "{error}");

    let namespace = [
        project_file("a.ts", "export function f(): number { return 1; }\n"),
        project_file(
            "entry.ts",
            "import * as ns from \"./a\";\nfunction g(): number { return ns.f(); }\n",
        ),
    ];
    let report =
        verify_project(&namespace, "entry.ts", Mode::Gradual, &ProofCompilerOptions::default())
            .expect("namespace imports should compile");
    assert!(!report.has_failures(), "{}", tsrs_proof::verify::format_report(&report));

    let package = [project_file(
        "entry.ts",
        "import { f } from \"pkg\";\nfunction g(): number { return f(); }\n",
    )];
    let error =
        verify_project(&package, "entry.ts", Mode::Gradual, &ProofCompilerOptions::default())
            .expect_err("bare module specifier should be rejected");
    assert!(
        error.contains("only relative module specifiers") || error.contains("Cannot find module"),
        "{error}"
    );
}

#[test]
fn project_checker_diagnostics_use_project_paths() {
    let files = [
        project_file("lib/bad.ts", "export function bad(): number { return \"x\"; }\n"),
        project_file(
            "entry.ts",
            "import { bad } from \"./lib/bad\";\nfunction main(): number { return bad(); }\n",
        ),
    ];
    let error = verify_project(&files, "entry.ts", Mode::Gradual, &ProofCompilerOptions::default())
        .expect_err("type error in imported module should fail");
    assert!(error.contains("lib/bad.ts("), "{error}");
    assert!(error.contains("error TS2322"), "{error}");
}

#[test]
fn project_trusted_dependency_changes_invalidate_certificates() {
    let original = [
        project_file(
            "dep.ts",
            "// @trusted\n// @ensures result >= 0\nexport function value(): number { return 1; }\n",
        ),
        project_file(
            "entry.ts",
            "import { value } from \"./dep\";\n// @verified\n// @ensures result >= 0\nexport function main(): number { return value(); }\n",
        ),
    ];
    let (program, report) = verify_project_with_program(
        &original,
        "entry.ts",
        Mode::Gradual,
        &ProofCompilerOptions::default(),
    )
    .expect("trusted project should verify");
    assert!(!report.has_failures(), "{}", tsrs_proof::verify::format_report(&report));
    let main = program.functions.iter().find(|function| function.name == "main").expect("main");
    let certificate = certificate_for_function(main, &program, Mode::Gradual)
        .expect("main certificate should be issued");
    replay_certificate(main, &program, Mode::Gradual, &certificate)
        .expect("certificate should replay");

    let changed = [
        project_file(
            "dep.ts",
            "// @trusted\n// @ensures result >= 0\nexport function value(): number { let x = 1; return x; }\n",
        ),
        original[1].clone(),
    ];
    let (changed_program, changed_report) = verify_project_with_program(
        &changed,
        "entry.ts",
        Mode::Gradual,
        &ProofCompilerOptions::default(),
    )
    .expect("changed trusted project should verify");
    assert!(
        !changed_report.has_failures(),
        "{}",
        tsrs_proof::verify::format_report(&changed_report)
    );
    let changed_main =
        changed_program.functions.iter().find(|function| function.name == "main").expect("main");
    let error = replay_certificate(changed_main, &changed_program, Mode::Gradual, &certificate)
        .expect_err("changed trusted dependency must invalidate certificate");
    assert!(error.contains("trusted dependency"), "{error}");
}

#[test]
fn project_verified_dependency_status_is_reported() {
    let files = [
        project_file(
            "dep.ts",
            "// @verified\n// @ensures result == 1\nexport function value(): number { return 1; }\n",
        ),
        project_file(
            "entry.ts",
            "import { value } from \"./dep\";\n// @verified\n// @ensures result == 1\nexport function main(): number { return value(); }\n",
        ),
    ];
    let report =
        verify_project(&files, "entry.ts", Mode::Gradual, &ProofCompilerOptions::default())
            .expect("project should verify");
    assert!(report.functions.iter().all(|function| function.status == FunctionStatus::Verified));
}

#[test]
fn project_emit_js_bundles_entry_exports_and_runs() {
    let files = [
        project_file(
            "lib.ts",
            "// @verified\n// @ensures result == x + x\nexport function double(x: number): number { return x + x; }\n",
        ),
        project_file(
            "entry.ts",
            "import { double as twice } from \"./lib\";\n// @verified\n// @ensures result == 4\nexport function main(): number { return twice(2); }\n// @verified\n// @ensures result == 7\nexport default function seven(): number { return 7; }\n",
        ),
    ];
    let javascript =
        emit_project_js(&files, "entry.ts", Mode::Gradual, &ProofCompilerOptions::default())
            .expect("project should emit a bundle");
    assert!(javascript.contains("postcondition failed in main"), "{javascript}");
    assert!(javascript.contains("export"), "{javascript}");
    let Ok(version) = std::process::Command::new("node").arg("--version").output() else {
        return;
    };
    if !version.status.success() {
        return;
    }
    let directory =
        std::env::temp_dir().join(format!("tsrs-proof-project-bundle-{}", std::process::id()));
    std::fs::create_dir_all(&directory).expect("create bundle dir");
    let bundle = directory.join("bundle.mjs");
    let harness = directory.join("harness.mjs");
    std::fs::write(&bundle, &javascript).expect("write bundle");
    std::fs::write(
        &harness,
        "import { main } from \"./bundle.mjs\";\nimport seven from \"./bundle.mjs\";\nif (main() !== 4 || seven() !== 7) process.exit(1);\n",
    )
    .expect("write harness");
    let output = std::process::Command::new("node")
        .arg(&harness)
        .output()
        .expect("run project bundle harness");
    let _ = std::fs::remove_dir_all(&directory);
    assert!(
        output.status.success(),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn project_default_reexport_and_imported_async_await() {
    let files = [
        project_file(
            "lib.ts",
            "// @verified\n// @ensures result == 5\n// @total\nexport default function value(): number { return 5; }\n// @verified\n// @ensures result == 2\n// @total\nexport async function compute(): Promise<number> { return 2; }\n",
        ),
        project_file("reexport.ts", "export { default as five } from \"./lib\";\n"),
        project_file(
            "entry.ts",
            "import { five as get } from \"./reexport\";\nimport { compute } from \"./lib\";\n// @verified\n// @ensures result == 7\n// @total\nexport async function main(): Promise<number> { return get() + await compute(); }\n",
        ),
    ];
    let report =
        verify_project(&files, "entry.ts", Mode::Gradual, &ProofCompilerOptions::default())
            .expect("default re-export and awaited async import should verify");
    assert!(!report.has_failures(), "{}", tsrs_proof::verify::format_report(&report));

    let unawaited = [
        files[0].clone(),
        project_file(
            "entry.ts",
            "import { compute } from \"./lib\";\n// @verified\n// @total\nasync function bad(): Promise<number> { return compute(); }\n",
        ),
    ];
    let error =
        verify_project(&unawaited, "entry.ts", Mode::Gradual, &ProofCompilerOptions::default())
            .expect_err("unawaited imported async call must be rejected");
    assert!(error.contains("must be awaited"), "{error}");
}

#[test]
fn project_bundle_preserves_semantics_with_duplicate_module_names() {
    let files = [
        project_file(
            "a.ts",
            "// @verified\n// @ensures result == 1\nexport function helper(): number { return 1; }\n",
        ),
        project_file(
            "b.ts",
            "// @verified\n// @ensures result == 2\nexport function helper(): number { return 2; }\n",
        ),
        project_file(
            "entry.ts",
            "import { helper as left } from \"./a\";\nimport { helper as right } from \"./b\";\n// @verified\n// @ensures result == 3\nexport function main(): number { return left() + right(); }\n",
        ),
    ];
    let javascript =
        emit_project_js(&files, "entry.ts", Mode::Gradual, &ProofCompilerOptions::default())
            .expect("duplicate-name project should bundle");
    let Ok(version) = std::process::Command::new("node").arg("--version").output() else {
        return;
    };
    if !version.status.success() {
        return;
    }
    let directory =
        std::env::temp_dir().join(format!("tsrs-proof-project-dup-{}", std::process::id()));
    std::fs::create_dir_all(&directory).expect("create duplicate-name bundle dir");
    let bundle = directory.join("bundle.mjs");
    let harness = directory.join("harness.mjs");
    std::fs::write(&bundle, &javascript).expect("write bundle");
    std::fs::write(
        &harness,
        "import { main } from \"./bundle.mjs\";\nif (main() !== 3) process.exit(1);\n",
    )
    .expect("write harness");
    let output = std::process::Command::new("node")
        .arg(&harness)
        .output()
        .expect("run duplicate-name harness");
    let _ = std::fs::remove_dir_all(&directory);
    assert!(
        output.status.success(),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn project_bundle_avoids_call_capture_by_parameters() {
    let files = [
        project_file(
            "lib.ts",
            "// @verified\n// @ensures result == 1\nexport function helper(): number { return 1; }\n",
        ),
        project_file(
            "entry.ts",
            "import { helper as h } from \"./lib\";\n// @verified\n// @ensures result == 1\nexport function main(helper: number): number { return h() + helper - helper; }\n",
        ),
    ];
    let javascript =
        emit_project_js(&files, "entry.ts", Mode::Gradual, &ProofCompilerOptions::default())
            .expect("shadowing project should bundle");
    assert!(javascript.contains("function helper_0"), "{javascript}");
    let Ok(version) = std::process::Command::new("node").arg("--version").output() else {
        return;
    };
    if !version.status.success() {
        return;
    }
    let directory =
        std::env::temp_dir().join(format!("tsrs-proof-project-capture-{}", std::process::id()));
    std::fs::create_dir_all(&directory).expect("create capture bundle dir");
    let bundle = directory.join("bundle.mjs");
    let harness = directory.join("harness.mjs");
    std::fs::write(&bundle, &javascript).expect("write bundle");
    std::fs::write(
        &harness,
        "import { main } from \"./bundle.mjs\";\nif (main(99) !== 1) process.exit(1);\n",
    )
    .expect("write harness");
    let output =
        std::process::Command::new("node").arg(&harness).output().expect("run capture harness");
    let _ = std::fs::remove_dir_all(&directory);
    assert!(
        output.status.success(),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn namespace_imports_and_star_exports_verify_and_emit() {
    let files = [
        project_file(
            "lib.ts",
            "// @verified\n// @ensures result == x + 1\nexport function inc(x: number): number { return x + 1; }\n",
        ),
        project_file("reexport.ts", "export * from \"./lib\";\n"),
        project_file(
            "entry.ts",
            "import * as lib from \"./lib\";\nimport { inc } from \"./reexport\";\n// @verified\n// @ensures result == 3\nexport function main(): number { return lib.inc(1) + inc(1) - 1; }\n",
        ),
    ];
    let report =
        verify_project(&files, "entry.ts", Mode::Gradual, &ProofCompilerOptions::default())
            .expect("namespace project should compile");
    assert!(!report.has_failures(), "{}", tsrs_proof::verify::format_report(&report));
    let javascript =
        emit_project_js(&files, "entry.ts", Mode::Gradual, &ProofCompilerOptions::default())
            .expect("namespace project should emit");
    assert!(javascript.contains("function main"), "{javascript}");
    assert!(javascript.contains("function inc"), "{javascript}");
}

#[test]
fn star_export_reexports_through_chain_to_entry_export_map() {
    let files = [
        project_file(
            "lib.ts",
            "// @verified\n// @ensures result == x + 1\nexport function inc(x: number): number { return x + 1; }\n",
        ),
        project_file("reexport.ts", "export * from \"./lib\";\n"),
        project_file(
            "entry.ts",
            "export * from \"./reexport\";\n// @verified\n// @ensures result == 2\nexport function main(): number { return 2; }\n",
        ),
    ];
    let outcome =
        verify_project_outcome(&files, "entry.ts", Mode::Gradual, &ProofCompilerOptions::default())
            .expect("star export project should compile");
    assert_eq!(outcome.exports.get("inc"), Some(&"inc".to_owned()));
    assert_eq!(outcome.exports.get("main"), Some(&"main".to_owned()));
    let javascript =
        emit_project_js(&files, "entry.ts", Mode::Gradual, &ProofCompilerOptions::default())
            .expect("star export project should emit");
    assert!(javascript.contains("export { inc"), "{javascript}");
}

#[test]
fn namespace_reexports_through_barrel_verify_and_emit() {
    let files = [
        project_file(
            "lib.ts",
            "// @verified\n// @ensures result == x + 1\nexport function inc(x: number): number { return x + 1; }\n// @verified\n// @ensures result == x + 2\nexport function split(x: number): number { return x + 2; }\n// @verified\n// @ensures result == x + 1\nexport async function ainc(x: number): Promise<number> { return x + 1; }\n",
        ),
        project_file(
            "barrel.ts",
            "export * as math from \"./lib\";\nexport * as alt from \"./lib\";\n",
        ),
        project_file(
            "entry.ts",
            "import { math as m, alt } from \"./barrel\";\n// @verified\n// @ensures result == 2\nexport function main(): number { return m.inc(1) + alt.split(1) - 3; }\n// @verified\n// @ensures result == 2\nexport async function amain(): Promise<number> { return await m.ainc(1); }\n",
        ),
    ];
    let outcome =
        verify_project_outcome(&files, "entry.ts", Mode::Gradual, &ProofCompilerOptions::default())
            .expect("namespace barrel project should compile");
    assert!(
        !outcome.report.has_failures(),
        "{}",
        tsrs_proof::verify::format_report(&outcome.report)
    );
    let javascript =
        emit_project_js(&files, "entry.ts", Mode::Gradual, &ProofCompilerOptions::default())
            .expect("namespace barrel project should emit");
    assert!(javascript.contains("function main"), "{javascript}");
    assert!(javascript.contains("function inc"), "{javascript}");
}

#[test]
fn namespace_reexport_entry_exports_and_preconditions_are_checked() {
    let entry_export = [
        project_file(
            "lib.ts",
            "// @verified\nexport function inc(x: number): number { return x + 1; }\n",
        ),
        project_file("entry.ts", "export * as math from \"./lib\";\n"),
    ];
    let error =
        verify_project(&entry_export, "entry.ts", Mode::Gradual, &ProofCompilerOptions::default())
            .expect_err("entry namespace export should be rejected");
    assert!(error.contains("namespace object, not a function"), "{error}");

    let unawaited = [
        project_file(
            "lib.ts",
            "// @verified\n// @ensures result == x\nexport async function id(x: number): Promise<number> { return x; }\n",
        ),
        project_file("barrel.ts", "export * as math from \"./lib\";\n"),
        project_file(
            "entry.ts",
            "import { math as m } from \"./barrel\";\nexport async function main(): Promise<number> { return m.id(1) as unknown as number; }\n",
        ),
    ];
    let error =
        verify_project(&unawaited, "entry.ts", Mode::Gradual, &ProofCompilerOptions::default())
            .expect_err("unawaited namespace async call should be rejected");
    assert!(error.contains("must be awaited"), "{error}");

    let failing = [
        project_file(
            "lib.ts",
            "// @trusted\n// @requires x > 0\n// @ensures result == x\nexport function positive(x: number): number { return x; }\n",
        ),
        project_file("barrel.ts", "export * as math from \"./lib\";\n"),
        project_file(
            "entry.ts",
            "import { math as m } from \"./barrel\";\n// @ensures result == 1\nexport function main(): number { return m.positive(-1); }\n",
        ),
    ];
    let report =
        verify_project(&failing, "entry.ts", Mode::Gradual, &ProofCompilerOptions::default())
            .expect("namespace project should verify");
    assert!(report.has_failures(), "{}", tsrs_proof::verify::format_report(&report));
}

#[test]
fn local_records_and_destructuring_verify_and_emit_publicly() {
    let source = "// @verified\n// @requires x == 1\n// @ensures result == 3\nfunction f(x: number): number { const p = { a: x, b: 2 }; const { a, b } = p; return a + b; }\n// @verified\n// @ensures result == 4\nfunction g(): number { let p: { a: number; ok: boolean } = { a: 1, ok: true }; p = { a: 4, ok: false }; return p.a; }\n";
    let report =
        verify_source("records.ts", source, Mode::Gradual).expect("records should verify publicly");
    assert!(!report.has_failures(), "{}", tsrs_proof::verify::format_report(&report));
    let program = lower_source("records.ts", source).expect("records should lower");
    let typescript = emit_ts(&program).expect("records should emit TypeScript");
    let diagnostics =
        check_source_with_options("records.ts", &typescript, &ProofCompilerOptions::default())
            .expect("instrumented records check should run");
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    let javascript = emit_js("records.ts", &typescript).expect("records should emit JavaScript");
    assert!(javascript.contains("function f"), "{javascript}");
    assert!(javascript.contains("function g"), "{javascript}");
}

#[test]
fn redesigned_aggregate_collections_and_arrays_verify_and_emit_publicly() {
    let source = "// @verified\n// @requires i == 0 || i == 1\n// @ensures result == 5\nfunction dyn(i: number): number { let a = [10, 20]; a[i] = 5; return a[i]; }\n// @verified\n// @ensures result == 1\nfunction copies(): number { let a = [1, 2]; const copy = [...a]; a[0] = 9; return copy[0]; }\n// @verified\n// @ensures result == 26\nfunction pushPop(): number { let a = [1, 2]; let n = a.push(3); let last = a.pop()!; return a.length * 10 + last + n; }\n// @verified\n// @ensures result == 6\nfunction collections(): number { const m = new Map<string, number>([[\"a\", 1], [\"b\", 2]]); const s = new Set<number>([1, 2, 2]); return m.get(\"a\")! + m.size + s.size + (s.has(2) ? 1 : 0); }\n";
    let report = verify_source("aggregates.ts", source, Mode::Gradual)
        .expect("aggregate redesign should verify publicly");
    assert!(!report.has_failures(), "{}", tsrs_proof::verify::format_report(&report));
    let program = lower_source("aggregates.ts", source).expect("aggregate source should lower");
    let typescript = emit_ts(&program).expect("aggregate source should emit TypeScript");
    let diagnostics =
        check_source_with_options("aggregates.ts", &typescript, &ProofCompilerOptions::default())
            .expect("instrumented aggregate check should run");
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    let javascript =
        emit_js("aggregates.ts", &typescript).expect("aggregate source should emit JavaScript");
    assert!(javascript.contains("function dyn"), "{javascript}");
    assert!(javascript.contains("function collections"), "{javascript}");
}

#[test]
fn namespace_binding_is_shadowed_by_local_parameter() {
    let files = [
        project_file(
            "lib.ts",
            "// @verified\n// @ensures result == 1\nexport function indexOf(x: string): number { return 1; }\n",
        ),
        project_file(
            "entry.ts",
            "import * as ns from \"./lib\";\n// @verified\n// @ensures result == 0\nfunction f(): number { let ns: string = \"abc\"; return ns.indexOf(\"a\"); }\n",
        ),
    ];
    let report =
        verify_project(&files, "entry.ts", Mode::Gradual, &ProofCompilerOptions::default())
            .expect("shadowed namespace binding should verify");
    assert!(!report.has_failures(), "{}", tsrs_proof::verify::format_report(&report));
}

#[test]
fn tuple_types_and_mixed_destructuring_verify_and_emit_publicly() {
    let source = "// @verified\n// @requires x == 2\n// @ensures result == 3\nfunction tuple(x: number): number { const t: [number, boolean] = [x, x > 0]; return t[1] ? t[0] + 1 : 0; }\n// @verified\n// @ensures result == 1\nfunction mixed(): number { const [a, b] = [1, true]; return b ? a : 0; }\n";
    let report = verify_source("tuples.ts", source, Mode::Gradual)
        .expect("tuple source should verify publicly");
    assert!(!report.has_failures(), "{}", tsrs_proof::verify::format_report(&report));
    let program = lower_source("tuples.ts", source).expect("tuple source should lower");
    let typescript = emit_ts(&program).expect("tuple source should emit TypeScript");
    let diagnostics =
        check_source_with_options("tuples.ts", &typescript, &ProofCompilerOptions::default())
            .expect("instrumented tuple check should run");
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    let javascript =
        emit_js("tuples.ts", &typescript).expect("tuple source should emit JavaScript");
    assert!(javascript.contains("function tuple"), "{javascript}");
    assert!(javascript.contains("function mixed"), "{javascript}");
}

#[test]
fn restricted_for_in_verifies_and_emits_publicly() {
    let source = "// @verified\n// @ensures result == 12\nfunction keys(): number { const p = { b: 1, a: 2 }; let out = 0; for (const k in p) { out = out * 10 + (k == \"b\" ? 1 : 2); } return out; }\n";
    let report = verify_source("forin.ts", source, Mode::Gradual)
        .expect("for-in source should verify publicly");
    assert!(!report.has_failures(), "{}", tsrs_proof::verify::format_report(&report));
    let program = lower_source("forin.ts", source).expect("for-in source should lower");
    let typescript = emit_ts(&program).expect("for-in source should emit TypeScript");
    let diagnostics =
        check_source_with_options("forin.ts", &typescript, &ProofCompilerOptions::default())
            .expect("instrumented for-in check should run");
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    let javascript =
        emit_js("forin.ts", &typescript).expect("for-in source should emit JavaScript");
    assert!(javascript.contains("function keys"), "{javascript}");
}

#[test]
fn imported_handler_uses_defining_module_and_checks_writes() {
    if std::env::var_os("TSRS_PROOF_Z3").is_none() {
        return;
    }
    let lib = r#"
        // @collections
        // @ensures externalStores(t, "x", t)
        // @ensures result === t
        export function read(t: {x: unknown, y: unknown}): object {
            t.x = t;
            return t;
        }
    "#;
    let entry = r#"
        import {lookup as load} from "./api";
        // @collections
        // @ensures result === false
        function read(): boolean { return false; }
        // @collections
        // @ensures result && sameValue(t.y, old(t.y))
        export function run(t: {x: unknown, y: unknown}): boolean {
            const p = new Proxy(t, {get: load});
            const v = p.x;
            return v === t && t.x === t;
        }
    "#;
    let check = |body: &str| {
        verify_project(
            &[
                project_file("ops.ts", body),
                project_file("api.ts", "export {read as lookup} from './ops';"),
                project_file("entry.ts", entry),
            ],
            "entry.ts",
            Mode::Strict,
            &ProofCompilerOptions::default(),
        )
        .unwrap()
    };
    let report = check(lib);
    assert!(!report.has_failures(), "{report:?}");
    let bad = check(&lib.replace("t.x = t;", "t.x = t; t.y = t;"));
    assert!(bad.has_failures());
    assert!(
        bad.functions.iter().any(|f| f.name == "run" && f.status == FunctionStatus::Failed),
        "{bad:?}"
    );
}
