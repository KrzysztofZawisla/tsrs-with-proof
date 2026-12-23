use tsrs_proof::cache::CertificateCache;
use tsrs_proof::compiler::ProofCompilerOptions;
use tsrs_proof::kernel::{
    Formula, KernelError, Lin, Proof, Rat, check, drop_formula_iteratively, drop_proof_iteratively,
    validate_formula,
};
use tsrs_proof::lower::lower_source;
use tsrs_proof::vc::{
    FunctionCertificate, MAX_CERTIFICATE_JSON_BYTES, Mode, ProgramCertificate,
    certificate_for_function, certificates_from_json, replay_certificate, verify_program,
};
use tsrs_proof::verify::{
    ProjectFile, trusted_base_report, verify_project_with_program,
    verify_source_with_program_with_options_cached,
};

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

#[test]
fn direct_api_formula_and_proof_work_limits_are_bounded() {
    let mut deep = Formula::True;
    for _ in 0..500 {
        deep = Formula::And(Box::new(deep), Box::new(Formula::True));
    }
    assert!(matches!(validate_formula(&deep), Err(KernelError::FormulaTooDeep)));
    assert!(matches!(
        check(std::slice::from_ref(&deep), &Proof::TrueIntro),
        Err(KernelError::FormulaTooDeep)
    ));

    let mut level = vec![Formula::True; 3000];
    while level.len() > 1 {
        let mut next = Vec::with_capacity(level.len().div_ceil(2));
        let mut index = 0;
        while index < level.len() {
            if index + 1 < level.len() {
                next.push(Formula::And(
                    Box::new(level[index].clone()),
                    Box::new(level[index + 1].clone()),
                ));
            } else {
                next.push(level[index].clone());
            }
            index += 2;
        }
        level = next;
    }
    let wide = level.pop().expect("wide formula");
    assert!(matches!(validate_formula(&wide), Err(KernelError::FormulaTooLarge)));
    assert!(matches!(
        check(std::slice::from_ref(&wide), &Proof::TrueIntro),
        Err(KernelError::FormulaTooLarge)
    ));

    let mut proofs = Vec::with_capacity(9000);
    for _ in 0..9000 {
        proofs.push(Proof::TrueIntro);
    }
    while proofs.len() > 1 {
        let mut next = Vec::with_capacity(proofs.len().div_ceil(2));
        let mut iter = proofs.into_iter();
        while let Some(left) = iter.next() {
            if let Some(right) = iter.next() {
                next.push(Proof::AndIntro(Box::new(left), Box::new(right)));
            } else {
                next.push(left);
            }
        }
        proofs = next;
    }
    let wide_proof = proofs.pop().expect("wide proof");
    assert!(matches!(check(&[], &wide_proof), Err(KernelError::ProofTooLarge)));
}

#[test]
fn certificate_replay_rejects_deep_direct_api_formula() {
    let source =
        "// @verified\n// @ensures result == x\nfunction f(x: number): number { return x; }\n";
    let program = lower_source("cert.ts", source).expect("source lowers");
    let function = program.functions.iter().find(|function| function.name == "f").expect("f");
    let mut certificate =
        certificate_for_function(function, &program, Mode::Gradual).expect("certificate");
    let mut deep = Formula::True;
    for _ in 0..200 {
        deep = Formula::And(Box::new(deep), Box::new(Formula::True));
    }
    certificate.obligations[0].context = vec![deep];
    let error = replay_certificate(function, &program, Mode::Gradual, &certificate)
        .expect_err("deep certificate formula must be rejected");
    assert!(error.contains("invalid formula"), "{error}");
}

#[test]
fn certificate_cache_hits_misses_and_recovers_from_corruption() {
    let root = std::env::temp_dir().join(format!("tsrs-proof-cache-api-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    let cache = CertificateCache::new(&root);
    let source =
        "// @verified\n// @ensures result == x\nfunction id(x: number): number { return x; }\n";
    let options = ProofCompilerOptions::default();
    let (_, report) = verify_source_with_program_with_options_cached(
        "main.ts",
        source,
        Mode::Gradual,
        &options,
        &cache,
    )
    .expect("first cached verification");
    assert_eq!(report.failed_count(), 0);
    assert!(cache.stats().misses >= 1);
    let (_, report) = verify_source_with_program_with_options_cached(
        "main.ts",
        source,
        Mode::Gradual,
        &options,
        &cache,
    )
    .expect("second cached verification");
    assert_eq!(report.failed_count(), 0);
    assert!(cache.stats().hits >= 1);

    let changed = format!("{source}// trailing comment\n");
    let (_, report) = verify_source_with_program_with_options_cached(
        "main.ts",
        &changed,
        Mode::Gradual,
        &options,
        &cache,
    )
    .expect("changed source verification");
    assert_eq!(report.failed_count(), 0);

    let entries = std::fs::read_dir(&root)
        .expect("cache directory")
        .filter_map(Result::ok)
        .map(|entry| entry.path())
        .filter(|path| path.extension().is_some_and(|extension| extension == "json"))
        .collect::<Vec<_>>();
    assert!(!entries.is_empty(), "cache entries");
    for entry in entries {
        std::fs::write(&entry, "{\"broken\":").expect("corrupt cache entry");
    }
    let (_, report) = verify_source_with_program_with_options_cached(
        "main.ts",
        &changed,
        Mode::Gradual,
        &options,
        &cache,
    )
    .expect("verification after cache corruption");
    assert_eq!(report.failed_count(), 0);
    assert!(cache.stats().stale >= 1);
    let (_, report) = verify_source_with_program_with_options_cached(
        "main.ts",
        &changed,
        Mode::Gradual,
        &options,
        &cache,
    )
    .expect("verification after cache repair");
    assert_eq!(report.failed_count(), 0);
    let _ = std::fs::remove_dir_all(&root);
}

#[test]
fn trusted_base_report_lists_coverage_and_trusted_assumptions() {
    let source = "// @verified\n// @ensures result == x\nfunction id(x: number): number { return x; }\n// @trusted\n// @ensures result == x\nfunction assumed(x: number): number { return x; }\n// @verified\n// @ensures result == x\nfunction identity(x: number): number {\n  let y = x;\n  if (x >= 0) { y = x; } else { y = x; }\n  return y;\n}\n";
    let program = lower_source("base.ts", source).expect("source lowers");
    let report = verify_program(&program, Mode::Gradual);
    let base = trusted_base_report(&program, &report);
    assert!(base.compiler_and_emitter_trusted);
    assert!(base.notes.iter().any(|note| note.contains("polynomial normalization")));
    assert!(base.notes.iter().any(|note| note.contains("scheduling")));
    let id = base.functions.iter().find(|entry| entry.function == "id").expect("id entry");
    assert!(id.core_validated, "{:?}", id.assumptions);
    let assumed =
        base.functions.iter().find(|entry| entry.function == "assumed").expect("trusted entry");
    assert!(
        assumed.assumptions.iter().any(|assumption| assumption.contains("trusted contract")),
        "{:?}",
        assumed.assumptions
    );
    let identity =
        base.functions.iter().find(|entry| entry.function == "identity").expect("identity entry");
    assert!(
        identity
            .assumptions
            .iter()
            .any(|assumption| assumption.contains("core translation validation")),
        "{:?}",
        identity.assumptions
    );
}

#[test]
fn certificate_cache_keys_distinguish_recursive_scc_members() {
    let source = "// @requires n >= 0\n// @ensures result >= 0\n// @decreases n\nfunction f(n: number): number {\n  if (n < 1) { return 0; }\n  return g(n - 1);\n}\n// @requires n >= 0\n// @ensures result >= 0\n// @decreases n\nfunction g(n: number): number {\n  if (n < 1) { return 0; }\n  return f(n - 1);\n}\n";
    let program = lower_source("mutual-cache.ts", source).expect("source lowers");
    let cache = CertificateCache::new(std::env::temp_dir().join("unused-proof-cache-key-test"));
    let f = program.functions.iter().find(|function| function.name == "f").expect("f");
    let g = program.functions.iter().find(|function| function.name == "g").expect("g");
    assert_ne!(
        cache.key_for(f, &program, Mode::Gradual),
        cache.key_for(g, &program, Mode::Gradual)
    );
}

#[test]
fn iterative_drop_handles_deep_formulas_and_proofs() {
    let mut formula = Formula::True;
    for _ in 0..20_000 {
        formula = Formula::Not(Box::new(formula));
    }
    drop_formula_iteratively(formula);
    let mut proof = Proof::TrueIntro;
    for _ in 0..20_000 {
        proof = Proof::AndElimL(Box::new(proof));
    }
    drop_proof_iteratively(proof);
}
