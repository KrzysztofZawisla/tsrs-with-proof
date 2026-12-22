use std::process::Command;

#[test]
fn proof_cli_verifies_basic_fixture() {
    let fixture = concat!(env!("CARGO_MANIFEST_DIR"), "/../tsrs_proof/tests/fixtures/basic.ts");
    let output = Command::new(env!("CARGO_BIN_EXE_tsrs"))
        .arg("--proof")
        .arg(fixture)
        .output()
        .expect("run tsrs --proof");
    assert!(output.status.success(), "stderr: {}", String::from_utf8_lossy(&output.stderr));
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(stdout.contains("proof mode: Gradual"));
    assert!(stdout.contains("abs: Verified"));
    assert!(stdout.contains("core sign: verified=true"));
}

#[test]
fn proof_cli_emits_javascript_with_runtime_checks() {
    let fixture = concat!(env!("CARGO_MANIFEST_DIR"), "/../tsrs_proof/tests/fixtures/basic.ts");
    let output_path = std::env::temp_dir().join(format!("tsrs-proof-{}.js", std::process::id()));
    let _ = std::fs::remove_file(&output_path);
    let output = Command::new(env!("CARGO_BIN_EXE_tsrs"))
        .arg("--proof")
        .arg("--proof-emit-js")
        .arg(&output_path)
        .arg(fixture)
        .output()
        .expect("run tsrs --proof --proof-emit-js");
    assert!(output.status.success(), "stderr: {}", String::from_utf8_lossy(&output.stderr));
    let javascript = std::fs::read_to_string(&output_path).expect("read emitted JavaScript");
    let _ = std::fs::remove_file(&output_path);
    assert!(javascript.contains("\"use strict\";"), "{javascript}");
    assert!(javascript.contains("function abs(x)"));
    assert!(javascript.contains("precondition failed in abs"));
    assert!(javascript.contains("postcondition failed in abs"));
    assert!(javascript.contains("function __div(a, b)"));
    assert!(javascript.contains("loop invariant failed at entry in sum"));
}

#[test]
fn proof_cli_rejects_type_errors_with_the_normal_checker() {
    let input_path =
        std::env::temp_dir().join(format!("tsrs-proof-type-error-{}.ts", std::process::id()));
    std::fs::write(&input_path, "function f(): number { return \"x\"; }\n")
        .expect("write invalid TypeScript");
    let output = Command::new(env!("CARGO_BIN_EXE_tsrs"))
        .arg("--proof")
        .arg(&input_path)
        .output()
        .expect("run tsrs --proof");
    let _ = std::fs::remove_file(&input_path);
    assert!(!output.status.success(), "type error should fail");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(stderr.contains("error TS"), "stderr: {stderr}");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(!stdout.contains("proof mode:"), "proof should not run after a type error: {stdout}");
}

#[test]
fn proof_cli_does_not_emit_javascript_on_proof_failure() {
    let input_path =
        std::env::temp_dir().join(format!("tsrs-proof-failure-{}.ts", std::process::id()));
    let output_path =
        std::env::temp_dir().join(format!("tsrs-proof-failure-{}.js", std::process::id()));
    let _ = std::fs::remove_file(&output_path);
    std::fs::write(&input_path, "// @ensures result == 0\nfunction f(): number { return 1; }\n")
        .expect("write failing proof");
    let output = Command::new(env!("CARGO_BIN_EXE_tsrs"))
        .arg("--proof")
        .arg("--proof-emit-js")
        .arg(&output_path)
        .arg(&input_path)
        .output()
        .expect("run tsrs --proof --proof-emit-js");
    let _ = std::fs::remove_file(&input_path);
    assert!(!output.status.success(), "proof failure should fail");
    assert!(!output_path.exists(), "failed verification must not write JavaScript");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(!stdout.contains("wrote "), "stdout: {stdout}");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("not emitting JavaScript because verification failed"),
        "stderr: {stderr}"
    );
}

#[test]
fn proof_cli_accepts_compiler_options_and_project_paths() {
    let input_path =
        std::env::temp_dir().join(format!("tsrs-proof-options-{}.ts", std::process::id()));
    std::fs::write(
        &input_path,
        "// @verified\n// @ensures result == 1\nfunction f(): number { return 1; }\n",
    )
    .expect("write valid proof input");
    let output = Command::new(env!("CARGO_BIN_EXE_tsrs"))
        .arg("--proof")
        .arg("--proof-target")
        .arg("es2020")
        .arg("--proof-module=es2020")
        .arg("--proof-lib")
        .arg("es2020")
        .arg("--proof-file-path")
        .arg("src/nested/app.ts")
        .arg(&input_path)
        .output()
        .expect("run tsrs --proof with options");
    let _ = std::fs::remove_file(&input_path);
    assert!(output.status.success(), "stderr: {}", String::from_utf8_lossy(&output.stderr));
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(stdout.contains("f: Verified"), "{stdout}");
}

#[test]
fn proof_cli_validates_compiler_options() {
    let input_path =
        std::env::temp_dir().join(format!("tsrs-proof-options-invalid-{}.ts", std::process::id()));
    std::fs::write(&input_path, "function f(): number { return 1; }\n").expect("write proof input");
    let target = Command::new(env!("CARGO_BIN_EXE_tsrs"))
        .arg("--proof")
        .arg("--proof-target")
        .arg("not-a-target")
        .arg(&input_path)
        .output()
        .expect("run tsrs --proof with invalid target");
    assert!(!target.status.success(), "invalid target should fail");
    let stderr = String::from_utf8_lossy(&target.stderr);
    assert!(stderr.contains("unknown proof compiler target"), "stderr: {stderr}");
    let path = Command::new(env!("CARGO_BIN_EXE_tsrs"))
        .arg("--proof")
        .arg("--proof-file-path")
        .arg("../escape.ts")
        .arg(&input_path)
        .output()
        .expect("run tsrs --proof with unsafe path");
    let _ = std::fs::remove_file(&input_path);
    assert!(!path.status.success(), "unsafe project path should fail");
    let stderr = String::from_utf8_lossy(&path.stderr);
    assert!(stderr.contains("project-relative path"), "stderr: {stderr}");
}

#[test]
fn proof_cli_strict_flag_controls_checker_strictness() {
    let input_path =
        std::env::temp_dir().join(format!("tsrs-proof-strict-{}.ts", std::process::id()));
    std::fs::write(&input_path, "function f(x) { return x; }\n")
        .expect("write untyped parameter source");
    let strict = Command::new(env!("CARGO_BIN_EXE_tsrs"))
        .arg("--proof")
        .arg(&input_path)
        .output()
        .expect("run strict proof check");
    assert!(!strict.status.success(), "strict checker should reject untyped parameter");
    let strict_stderr = String::from_utf8_lossy(&strict.stderr);
    assert!(strict_stderr.contains("error TS"), "stderr: {strict_stderr}");
    let relaxed = Command::new(env!("CARGO_BIN_EXE_tsrs"))
        .arg("--proof")
        .arg("--proof-no-strict")
        .arg(&input_path)
        .output()
        .expect("run relaxed proof check");
    let _ = std::fs::remove_file(&input_path);
    assert!(!relaxed.status.success(), "proof lowering still requires typed parameters");
    let relaxed_stderr = String::from_utf8_lossy(&relaxed.stderr);
    assert!(!relaxed_stderr.contains("error TS"), "stderr: {relaxed_stderr}");
    assert!(relaxed_stderr.contains("needs a type annotation"), "stderr: {relaxed_stderr}");
}

#[test]
fn proof_cli_saves_and_replays_certificates() {
    let base = std::env::temp_dir().join(format!("tsrs-proof-cert-{}", std::process::id()));
    let input_path = base.with_extension("ts");
    let cert_path = base.with_extension("json");
    let source = "// @verified\n// @ensures result == 1\nfunction f(): number { return 1; }\nfunction unused(): number { return 2; }\n";
    std::fs::write(&input_path, source).expect("write certificate input");
    let _ = std::fs::remove_file(&cert_path);
    let save = Command::new(env!("CARGO_BIN_EXE_tsrs"))
        .arg("--proof")
        .arg("--proof-save-certificates")
        .arg(&cert_path)
        .arg(&input_path)
        .output()
        .expect("run certificate save");
    assert!(save.status.success(), "stderr: {}", String::from_utf8_lossy(&save.stderr));
    let save_stdout = String::from_utf8_lossy(&save.stdout);
    assert!(save_stdout.contains("wrote certificates"), "{save_stdout}");
    let json = std::fs::read_to_string(&cert_path).expect("read certificate file");
    assert!(json.contains("\"function\":\"f\""), "{json}");
    let replay = Command::new(env!("CARGO_BIN_EXE_tsrs"))
        .arg("--proof")
        .arg("--proof-replay-certificates")
        .arg(&cert_path)
        .arg(&input_path)
        .output()
        .expect("run certificate replay");
    assert!(replay.status.success(), "stderr: {}", String::from_utf8_lossy(&replay.stderr));
    let replay_stdout = String::from_utf8_lossy(&replay.stdout);
    assert!(replay_stdout.contains("certificate f: replayed"), "{replay_stdout}");
    assert!(replay_stdout.contains("certificate unused: not certified"), "{replay_stdout}");
    std::fs::write(
        &input_path,
        "// @verified\n// @ensures result == 1\nfunction f(): number { let x = 1; return 1; }\n",
    )
    .expect("write changed input");
    let stale = Command::new(env!("CARGO_BIN_EXE_tsrs"))
        .arg("--proof")
        .arg("--proof-replay-certificates")
        .arg(&cert_path)
        .arg(&input_path)
        .output()
        .expect("run stale certificate replay");
    let _ = std::fs::remove_file(&input_path);
    let _ = std::fs::remove_file(&cert_path);
    assert!(!stale.status.success(), "stale certificate should fail");
    let stale_stderr = String::from_utf8_lossy(&stale.stderr);
    assert!(stale_stderr.contains("certificate replay failed"), "stderr: {stale_stderr}");
}

#[test]
fn proof_cli_verifies_a_multi_file_project() {
    let root = std::env::temp_dir().join(format!("tsrs-proof-project-{}", std::process::id()));
    std::fs::create_dir_all(&root).expect("create project dir");
    let lib = root.join("lib.ts");
    let entry = root.join("entry.ts");
    std::fs::write(
        &lib,
        "// @verified\n// @ensures result == x + x\nexport function double(x: number): number { return x + x; }\n",
    )
    .expect("write lib");
    std::fs::write(
        &entry,
        "import { double as twice } from \"./lib\";\n// @verified\n// @ensures result == 4\nexport function main(): number { return twice(2); }\n",
    )
    .expect("write entry");
    let output = Command::new(env!("CARGO_BIN_EXE_tsrs"))
        .arg("--proof")
        .arg("--proof-project-root")
        .arg(&root)
        .arg(&entry)
        .arg(&lib)
        .output()
        .expect("run project proof");
    let _ = std::fs::remove_file(&entry);
    let _ = std::fs::remove_file(&lib);
    let _ = std::fs::remove_dir(&root);
    assert!(output.status.success(), "stderr: {}", String::from_utf8_lossy(&output.stderr));
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(stdout.contains("entry.ts:main: Verified"), "{stdout}");
    assert!(stdout.contains("lib.ts:double: Verified"), "{stdout}");
}

#[test]
fn proof_cli_project_emits_and_replays_certificates() {
    let root = std::env::temp_dir().join(format!("tsrs-proof-project-cert-{}", std::process::id()));
    std::fs::create_dir_all(&root).expect("create project dir");
    let lib = root.join("lib.ts");
    let entry = root.join("entry.ts");
    let output_js = root.join("bundle.mjs");
    let certs = root.join("certs.json");
    std::fs::write(
        &lib,
        "// @verified\n// @ensures result == x + x\nexport function double(x: number): number { return x + x; }\n",
    )
    .expect("write lib");
    std::fs::write(
        &entry,
        "import { double as twice } from \"./lib\";\n// @verified\n// @ensures result == 4\nexport function main(): number { return twice(2); }\n",
    )
    .expect("write entry");
    let emit = Command::new(env!("CARGO_BIN_EXE_tsrs"))
        .arg("--proof")
        .arg("--proof-project-root")
        .arg(&root)
        .arg("--proof-emit-js")
        .arg(&output_js)
        .arg(&entry)
        .arg(&lib)
        .output()
        .expect("run project emit");
    assert!(emit.status.success(), "stderr: {}", String::from_utf8_lossy(&emit.stderr));
    let javascript = std::fs::read_to_string(&output_js).expect("read project bundle");
    assert!(javascript.contains("postcondition failed in main"), "{javascript}");
    let save = Command::new(env!("CARGO_BIN_EXE_tsrs"))
        .arg("--proof")
        .arg("--proof-project-root")
        .arg(&root)
        .arg("--proof-save-certificates")
        .arg(&certs)
        .arg(&entry)
        .arg(&lib)
        .output()
        .expect("run project certificate save");
    assert!(save.status.success(), "stderr: {}", String::from_utf8_lossy(&save.stderr));
    let replay = Command::new(env!("CARGO_BIN_EXE_tsrs"))
        .arg("--proof")
        .arg("--proof-project-root")
        .arg(&root)
        .arg("--proof-replay-certificates")
        .arg(&certs)
        .arg(&entry)
        .arg(&lib)
        .output()
        .expect("run project certificate replay");
    let stdout = String::from_utf8_lossy(&replay.stdout);
    let stderr = String::from_utf8_lossy(&replay.stderr);
    let _ = std::fs::remove_file(&lib);
    let _ = std::fs::remove_file(&entry);
    let _ = std::fs::remove_file(&output_js);
    let _ = std::fs::remove_file(&certs);
    let _ = std::fs::remove_dir(&root);
    assert!(replay.status.success(), "stdout: {stdout}\nstderr: {stderr}");
    assert!(stdout.contains("certificate entry.ts:main: replayed"), "{stdout}");
    assert!(stdout.contains("certificate lib.ts:double: replayed"), "{stdout}");
}

#[test]
fn proof_cli_cache_json_list_filter_and_clean() {
    let root = std::env::temp_dir().join(format!("tsrs-proof-cache-cli-{}", std::process::id()));
    std::fs::create_dir_all(&root).expect("create cache test dir");
    let file = root.join("main.ts");
    let cache = root.join("cache");
    std::fs::write(
        &file,
        "// @verified\n// @ensures result == x\nfunction id(x: number): number { return x; }\n// @verified\n// @ensures result == x + x\nfunction double(x: number): number { return x + x; }\n",
    )
    .expect("write source");
    let first = Command::new(env!("CARGO_BIN_EXE_tsrs"))
        .arg("--proof")
        .arg("--proof-cache-dir")
        .arg(&cache)
        .arg("--proof-json")
        .arg(&file)
        .output()
        .expect("run first cached verification");
    let first_stdout = String::from_utf8_lossy(&first.stdout);
    let first_stderr = String::from_utf8_lossy(&first.stderr);
    assert!(first.status.success(), "stdout: {first_stdout}\nstderr: {first_stderr}");
    assert!(first_stdout.trim_start().starts_with('{'), "{first_stdout}");
    assert!(first_stdout.contains("\"status\": \"Verified\""), "{first_stdout}");
    assert!(first_stderr.contains("miss(es)"), "{first_stderr}");
    let second = Command::new(env!("CARGO_BIN_EXE_tsrs"))
        .arg("--proof")
        .arg("--proof-cache-dir")
        .arg(&cache)
        .arg(&file)
        .output()
        .expect("run second cached verification");
    let second_stdout = String::from_utf8_lossy(&second.stdout);
    assert!(second.status.success(), "{second_stdout}");
    assert!(second_stdout.contains("2 hit(s)"), "{second_stdout}");
    let list = Command::new(env!("CARGO_BIN_EXE_tsrs"))
        .arg("--proof")
        .arg("--proof-list-obligations")
        .arg(&file)
        .output()
        .expect("run obligation list");
    let list_stdout = String::from_utf8_lossy(&list.stdout);
    assert!(list.status.success(), "{list_stdout}");
    assert!(list_stdout.contains("id ensures [ok]"), "{list_stdout}");
    assert!(list_stdout.contains("double ensures [ok]"), "{list_stdout}");
    let filtered = Command::new(env!("CARGO_BIN_EXE_tsrs"))
        .arg("--proof")
        .arg("--proof-filter")
        .arg("double")
        .arg(&file)
        .output()
        .expect("run filtered report");
    let filtered_stdout = String::from_utf8_lossy(&filtered.stdout);
    assert!(filtered.status.success(), "{filtered_stdout}");
    assert!(filtered_stdout.contains("double: Verified"), "{filtered_stdout}");
    assert!(!filtered_stdout.contains("id: Verified"), "{filtered_stdout}");
    let cleaned = Command::new(env!("CARGO_BIN_EXE_tsrs"))
        .arg("--proof")
        .arg("--proof-cache-dir")
        .arg(&cache)
        .arg("--proof-clean-cache")
        .arg("--proof-json")
        .arg(&file)
        .output()
        .expect("run cleaned cache");
    let cleaned_stdout = String::from_utf8_lossy(&cleaned.stdout);
    let cleaned_stderr = String::from_utf8_lossy(&cleaned.stderr);
    assert!(cleaned.status.success(), "{cleaned_stderr}");
    assert!(cleaned_stdout.trim_start().starts_with('{'), "{cleaned_stdout}");
    assert!(cleaned_stderr.contains("miss(es)"), "{cleaned_stderr}");
    let _ = std::fs::remove_dir_all(&root);
}

#[test]
fn proof_cli_discovers_dependencies_and_compares_entry_exports() {
    let dir = std::env::temp_dir().join(format!("tsrs-proof-quality-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let lib = dir.join("lib.ts");
    let entry = dir.join("index.ts");
    std::fs::write(&entry, "export { next as increment } from './lib';\n").unwrap();
    let source = "// @requires x >= 0\n// @ensures result >= x\nexport function next(x:number):number {return x+1;}\n";
    std::fs::write(&lib, source).unwrap();
    let invoke = |flags: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_tsrs"))
            .current_dir(&dir)
            .args([
                "--proof",
                "--proof-project-root",
                ".",
                "--proof-discover",
                "--proof-jobs",
                "3",
                "--proof-min-coverage",
                "100",
                "--proof-cache-dir",
                "cache",
            ])
            .args(flags)
            .arg("index.ts")
            .output()
            .unwrap()
    };
    let first = invoke(&["--proof-api-save", "base.json"]);
    assert!(first.status.success(), "{}", String::from_utf8_lossy(&first.stderr));
    let compare = || invoke(&["--proof-api-check", "base.json", "--proof-json"]);
    std::fs::write(&lib, format!("// moved\n{source}")).unwrap();
    let moved = compare();
    let log = String::from_utf8_lossy(&moved.stderr);
    assert!(moved.status.success() && log.contains("1 hit(s)"), "{log}");
    assert!(String::from_utf8_lossy(&moved.stdout).contains("\"contracted_verified\": 1"));
    std::fs::write(&lib, source.replace("x >= 0", "x >= 1")).unwrap();
    let stronger = compare();
    assert!(
        !stronger.status.success()
            && String::from_utf8_lossy(&stronger.stderr).contains("preconditions")
    );
    std::fs::write(&lib, source.replace("result >= x", "result >= 0")).unwrap();
    let weaker = compare();
    assert!(
        !weaker.status.success()
            && String::from_utf8_lossy(&weaker.stderr).contains("postconditions")
    );
    std::fs::write(&lib, source.replace("result >= x", "result > x")).unwrap();
    assert!(compare().status.success());
    std::fs::write(&entry, "export { next as other } from './lib';\n").unwrap();
    assert!(String::from_utf8_lossy(&compare().stderr).contains("removed export"));
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn proof_cli_rejects_empty_coverage_and_invalid_budgets() {
    let path = std::env::temp_dir().join(format!("tsrs-coverage-{}.ts", std::process::id()));
    std::fs::write(&path, "// @ensures true\nexport function trivial(x:number): number{return x;}")
        .unwrap();
    for flag in [
        "--proof-public",
        "--proof-min-coverage=1",
        "--proof-timeout-ms=0",
        "--proof-memory-mb=0",
        "--proof-jobs=65",
    ] {
        let out = Command::new(env!("CARGO_BIN_EXE_tsrs"))
            .args(["--proof", flag])
            .arg(&path)
            .output()
            .unwrap();
        assert!(!out.status.success(), "{flag}");
    }
    let _ = std::fs::remove_file(path);
}

#[test]
fn proof_quality_controls_and_inference() {
    let dir = std::env::temp_dir().join(format!("tsrs-axioms-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let invoke = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_tsrs"))
            .current_dir(&dir)
            .arg("--proof")
            .args(args)
            .arg("a.ts")
            .output()
            .unwrap()
    };
    let save = |s: &str| std::fs::write(dir.join("a.ts"), s).unwrap();
    let src = "// @ensures result == x + 7\nexport function f(x:number):number{\nreturn x+7;}";
    save(src);
    let base = invoke(&["--proof-api-save", "v1.json"]);
    assert!(base.status.success(), "{base:?}");
    save(&src.replace("return", "// @assume x >= 0\nreturn"));
    let out = invoke(&["--proof-api-check", "v1.json"]);
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("new axiom"), "{out:?}");
    assert!(!invoke(&["--proof-no-assumptions"]).status.success());
    assert!(invoke(&["--proof-strict-coverage", "--proof-min-coverage", "100"]).status.success());
    save("// @ensures result >= 0\nfunction f(x:number):number{\n// @assume x >= 0\nreturn x;}");
    assert!(!invoke(&["--proof-strict-coverage", "--proof-min-coverage", "1"]).status.success());
    save("// @ensures result >= 0\nfunction f(x:number):number{\n// @assume false\nreturn x;}");
    assert!(!invoke(&["--proof-reject-vacuous"]).status.success());
    save("// @trusted\n// @ensures result == x\nfunction f(x:number):number{return x;}");
    assert!(!invoke(&["--proof-no-trusted"]).status.success());
    let trusted = "// @trusted\n// @ensures result > x\nfunction helper(x:number):number{return x+1;}\n// @ensures result > x\nexport function api(x:number):number{return helper(x);}";
    save(trusted);
    let initial = invoke(&["--proof-api-save", "trusted.json"]);
    assert!(initial.status.success(), "{initial:?}");
    save(&trusted.replacen("result > x", "result > x + 1", 1));
    let changed = invoke(&["--proof-api-check", "trusted.json"]);
    assert!(!changed.status.success());
    assert!(String::from_utf8_lossy(&changed.stderr).contains("new axiom @trusted"), "{changed:?}");
    save("function f(x:number):number{return x+7;}");
    let out = invoke(&["--proof-json", "--proof-quality", "--proof-infer"]);
    assert!(out.status.success(), "{out:?}");
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(text.contains("old(x) + 7"), "{text}");
    save(
        "// @requires x >= 0\nfunction down(x:number):number{let i=x;while(i>0){i=i-1;}return i;}",
    );
    let out = invoke(&["--proof-infer"]);
    assert!(out.status.success(), "{out:?}");
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(text.contains("@invariant i <= x") && text.contains("@decreases i - 0 + 1"), "{text}");
    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn proof_equivalence_and_contract_strength() {
    if std::env::var_os("TSRS_PROOF_Z3").is_none() {
        return;
    }
    let dir = std::env::temp_dir().join(format!("tsrs-same-value-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let invoke = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_tsrs"))
            .current_dir(&dir)
            .arg("--proof")
            .args(args)
            .output()
            .unwrap()
    };
    let compare = |body: &str| {
        std::fs::write(dir.join("b.ts"), format!("function f(x:number):number{{{body}}}")).unwrap();
        invoke(&["--proof-equivalent", "a.ts", "b.ts", "--proof-json"])
    };
    std::fs::write(dir.join("a.ts"), "function f(x:number):number{return x;}").unwrap();
    let same = compare("if(x>0){return x;}return x;");
    assert!(same.status.success(), "{same:?}");
    let diff = compare("return x+0;");
    assert!(!diff.status.success());
    assert!(String::from_utf8_lossy(&diff.stdout).contains("counterexample"), "{diff:?}");
    let unsupported = compare("while(x>0){while(x>1){x=x-1;}x=x-1;}return x;");
    assert!(!unsupported.status.success());
    assert!(String::from_utf8_lossy(&unsupported.stdout).contains(r#""equivalent":null"#));
    std::fs::write(
        dir.join("a.ts"),
        "// @ensures result >= 0\nfunction f(x:number):number{return 0;}",
    )
    .unwrap();
    let out = invoke(&["--proof-strength", "a.ts"]);
    assert!(out.status.success(), "{out:?}");
    assert!(String::from_utf8_lossy(&out.stdout).contains("return 1 => survived"), "{out:?}");
    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn proof_products_cover_loops_aliased_heaps_traps_and_schedules() {
    if std::env::var_os("TSRS_PROOF_Z3").is_none() {
        return;
    }
    let dir = std::env::temp_dir().join(format!("tsrs-products-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let invoke = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_tsrs"))
            .current_dir(&dir)
            .arg("--proof")
            .args(args)
            .output()
            .unwrap()
    };
    let compare = |a: &str, b: &str, expected: &str| {
        std::fs::write(dir.join("a.ts"), a).unwrap();
        std::fs::write(dir.join("b.ts"), b).unwrap();
        let out = invoke(&["--proof-equivalent", "a.ts", "b.ts", "--proof-json"]);
        let text = String::from_utf8_lossy(&out.stdout);
        assert_eq!(out.status.success(), expected == "true", "{text} {:?}", out.stderr);
        assert!(text.contains(&format!(r#""equivalent":{expected}"#)), "{text}");
    };
    let strength = |label: &str| {
        let out = invoke(&["--proof-strength", "a.ts"]);
        let text = String::from_utf8_lossy(&out.stdout);
        assert!(
            out.status.success()
                && text.lines().any(|s| s.contains(label) && s.contains("survived")),
            "{text} {:?}",
            out.stderr
        );
    };
    let looped = "function f(x:boolean):boolean{while(x){x=false;}return x;}";
    compare(looped, &looped.replace("x=false;", "x=!x;"), "true");
    compare(looped, &looped.replace("return x;", "return true;"), "false");
    std::fs::write(dir.join("a.ts"), format!("// @ensures result || !result\n{looped}")).unwrap();
    strength("return true");
    let endless = "function f(x:boolean):boolean{while(x){x=true;}return false;}";
    compare(endless, "function f(x:boolean):boolean{return false;}", "null");
    let record = "// @collections\n// @ensures result === a\nexport function f(a: { value: unknown },b:object):object{a.value=b;return a;}";
    compare(record, &record.replace("a.value=b;", "const c=b;a.value=c;"), "true");
    compare(record, &record.replace("a.value=b;", "a.value=a;"), "false");
    strength("omit effect");
    let aliased = record.replace("// @ensures", "// @requires a === b\n// @ensures");
    compare(&aliased, &aliased.replace("a.value=b;", "a.value=a;"), "true");
    compare(record, &record.replace("return a;", "return b;"), "false");
    compare(record, &record.replace("return a;", "throw b;"), "false");
    let ordered = "// @collections\n// @ensures result === m\nfunction f(m:Set<object>,a:object,b:object):Set<object>{m.add(a);m.add(b);return m;}";
    compare(ordered, &ordered.replace("m.add(a);m.add(b);", "m.add(b);m.add(a);"), "false");
    let proxy = record.replace(
        "a.value=b;",
        "const p=new Proxy(a,{get(t,k){t.value=b;return b;}});const v=p.value;",
    );
    compare(&proxy, &proxy, "true");
    compare(&proxy, &proxy.replace("t.value=b", "t.value=t"), "false");
    strength("clear slot");
    let jobs = include_str!("../../../tsrs_proof/tests/fixtures/progress.ts")
        .split("// @collections")
        .next()
        .unwrap();
    let race = format!(
        "{jobs}// @collections\n// @schedule q\n// @total\n// @ensures result || !result\nexport function f(q:Jobs):Promise<boolean>{{q.post(\"a\",()=>{{q.resolveWhen(true,true);}});q.post(\"b\",()=>{{q.resolveWhen(true,false);}});q.drain();return q.result();}}"
    );
    compare(&race, &race.replace("true,true", "true,!false"), "true");
    compare(&race, &race.replace("true,true", "true,false"), "false");
    strength("flip boolean");
    compare(&race, &race.replace("\"a\"", "\"b\""), "null");
    let reaction = "export async function f():Promise<number>{let x=0;Promise.resolve(0).then(()=>{x=x+1;});await 0;return x;}";
    compare(reaction, &reaction.replace("x+1", "x+2"), "false");
    std::fs::write(dir.join("a.ts"), format!("// @ensures result >= 0\n{reaction}")).unwrap();
    strength("zero literal");
    let _ = std::fs::remove_dir_all(dir);
}
