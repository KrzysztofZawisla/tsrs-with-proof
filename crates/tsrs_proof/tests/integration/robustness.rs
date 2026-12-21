use tsrs_proof::compiler::ProofCompilerOptions;
use tsrs_proof::kernel::{Formula, KernelError, Lin, Proof, Rat, check};
use tsrs_proof::lower::lower_source;
use tsrs_proof::vc::{
    FunctionCertificate, MAX_CERTIFICATE_JSON_BYTES, Mode, ProgramCertificate,
    certificate_for_function, certificates_from_json,
};
use tsrs_proof::verify::{ProjectFile, verify_project_with_program};

#[test]
fn kernel_rejects_invalid_and_overflowing_proofs() {
    assert!(check(&[], &Proof::AndElimL(Box::new(Proof::TrueIntro))).is_err());
    assert!(
        check(
            &[],
            &Proof::Cut {
                formula: Formula::False,
                proof_of_formula: Box::new(Proof::TrueIntro),
                proof_of_goal: Box::new(Proof::TrueIntro),
            }
        )
        .is_err()
    );
    assert!(
        check(
            &[],
            &Proof::Cases {
                cond: Formula::False,
                when_true: Box::new(Proof::TrueIntro),
                when_false: Box::new(Proof::TrueIntro),
            }
        )
        .is_err()
    );
    assert!(check(&[], &Proof::Omega { goal: Formula::False, cert: vec![(0, Rat::ONE)] }).is_err());
    let negative = Rat::new(-1, 1).expect("negative rational");
    assert!(
        check(
            &[Formula::le(Lin::constant(Rat::ZERO), Lin::constant(Rat::ONE))],
            &Proof::Omega { goal: Formula::False, cert: vec![(0, negative)] }
        )
        .is_err()
    );
    let overflow = Rat::from_i128(i128::MAX);
    assert!(
        check(
            &[Formula::le(Lin::constant(Rat::ZERO), Lin::constant(overflow))],
            &Proof::Omega { goal: Formula::False, cert: vec![(0, overflow)] }
        )
        .is_err()
    );
    assert!(Rat::from_i128(i128::MIN).checked_neg().is_none());
    assert!(overflow.checked_add(overflow).is_none());

    let mut deep = Proof::TrueIntro;
    for _ in 0..200 {
        deep = Proof::AndIntro(Box::new(deep), Box::new(Proof::TrueIntro));
    }
    assert!(matches!(check(&[], &deep), Err(KernelError::ProofTooDeep)));
    let mut malformed_deep = Proof::TrueIntro;
    for _ in 0..200 {
        malformed_deep = Proof::AndElimL(Box::new(malformed_deep));
    }
    assert!(matches!(check(&[], &malformed_deep), Err(KernelError::ProofTooDeep)));
}

#[test]
fn rational_and_proof_json_reject_invalid_values() {
    assert!(serde_json::from_str::<Rat>(r#"{"num":1,"den":0}"#).is_err());
    assert!(serde_json::from_str::<Rat>(r#"{"num":1,"den":-1}"#).is_err());
    assert!(serde_json::from_str::<Rat>(r#"{"num":2,"den":2}"#).is_err());
    assert!(serde_json::from_str::<Rat>(r#"{"num":1,"den":2}"#).is_ok());

    let proof = Proof::Omega { goal: Formula::False, cert: vec![(0, Rat::ONE)] };
    let json = serde_json::to_string(&proof).expect("serialize proof");
    assert!(json.contains("\"den\""), "{json}");
    let malformed = json.replacen("\"den\":1", "\"den\":0", 1);
    assert_ne!(malformed, json);
    assert!(serde_json::from_str::<Proof>(&malformed).is_err());
}

#[test]
fn certificate_json_rejects_malformed_truncated_deep_and_oversized_inputs() {
    let source =
        "// @verified\n// @ensures result == x\nfunction f(x: number): number { return x; }\n";
    let program = lower_source("cert.ts", source).expect("source lowers");
    let function = program.functions.iter().find(|function| function.name == "f").expect("f");
    let mut certificate =
        certificate_for_function(function, &program, Mode::Gradual).expect("certificate");
    assert!(!certificate.obligations.is_empty());
    certificate.obligations[0].proof =
        Proof::Omega { goal: Formula::False, cert: vec![(0, Rat::ONE)] };
    let json = certificate.to_json().expect("serialize certificate");
    assert!(json.contains("\"den\":1"), "{json}");
    let malformed_rational = json.replacen("\"den\":1", "\"den\":0", 1);
    assert_ne!(malformed_rational, json);
    assert!(FunctionCertificate::from_json(&malformed_rational).is_err());

    for cut in [0, json.len() / 4, json.len() / 2, json.len() - 1] {
        assert!(FunctionCertificate::from_json(&json[..cut]).is_err(), "cut {cut}");
    }
    let mut wrong_type: serde_json::Value = serde_json::from_str(&json).expect("json");
    wrong_type["mode"] = serde_json::Value::from(42);
    assert!(FunctionCertificate::from_json(&wrong_type.to_string()).is_err());
    let mut wrong_function: serde_json::Value = serde_json::from_str(&json).expect("json");
    wrong_function["function"] = serde_json::Value::from(7);
    assert!(FunctionCertificate::from_json(&wrong_function.to_string()).is_err());

    let deep = format!("{}{}", "[".repeat(300), "]".repeat(300));
    assert!(FunctionCertificate::from_json(&deep).is_err());
    let oversized = " ".repeat(MAX_CERTIFICATE_JSON_BYTES + 1);
    let error = FunctionCertificate::from_json(&oversized).expect_err("oversized input");
    assert!(error.contains("exceeds"), "{error}");
    let error = certificates_from_json(&oversized).expect_err("oversized list");
    assert!(error.contains("exceeds"), "{error}");
    let error = ProgramCertificate::from_json(&oversized).expect_err("oversized program");
    assert!(error.contains("exceeds"), "{error}");
}

#[test]
fn program_certificate_rejects_duplicate_and_missing_dependencies() {
    let files = [
        ProjectFile {
            path: "lib.ts".to_owned(),
            source: "// @verified\n// @ensures result == x\nexport function id(x: number): number { return x; }\n".to_owned(),
        },
        ProjectFile {
            path: "entry.ts".to_owned(),
            source: "import { id as identity } from \"./lib\";\n// @verified\n// @ensures result == 1\nexport function main(): number { return identity(1); }\n".to_owned(),
        },
    ];
    let (program, _) = verify_project_with_program(
        &files,
        "entry.ts",
        Mode::Gradual,
        &ProofCompilerOptions::default(),
    )
    .expect("project verifies");
    let main = program.functions.iter().find(|function| function.name == "main").expect("main");
    let certificate = certificate_for_function(main, &program, Mode::Gradual).expect("certificate");
    let flat = ProgramCertificate::from_certificates(vec![certificate]);
    flat.replay_all(&program, Mode::Gradual).expect("flat replay");

    let mut duplicate =
        ProgramCertificate::from_json(&flat.to_json().expect("flat json")).expect("parse flat");
    let copy = duplicate.functions[0].clone();
    duplicate.functions.push(copy);
    let error = duplicate.replay_all(&program, Mode::Gradual).expect_err("duplicate row");
    assert!(error.contains("duplicate certificate"), "{error}");

    let mut missing =
        ProgramCertificate::from_json(&flat.to_json().expect("flat json")).expect("parse flat");
    missing.functions.retain(|entry| entry.function == "main");
    let error = missing.replay_all(&program, Mode::Gradual).expect_err("missing dependency");
    assert!(error.contains("missing certificate for dependency"), "{error}");

    let mut wrong_type: serde_json::Value =
        serde_json::from_str(&flat.to_json().expect("flat json")).expect("json");
    wrong_type["functions"] = serde_json::Value::from("not an array");
    assert!(ProgramCertificate::from_json(&wrong_type.to_string()).is_err());
    assert!(ProgramCertificate::from_json("{").is_err());
}
