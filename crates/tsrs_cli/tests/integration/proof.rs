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
    assert!(javascript.contains("function abs(x)"));
    assert!(javascript.contains("precondition failed in abs"));
    assert!(javascript.contains("postcondition failed in abs"));
    assert!(javascript.contains("function __div(a, b)"));
    assert!(javascript.contains("loop invariant failed at entry in sum"));
}
