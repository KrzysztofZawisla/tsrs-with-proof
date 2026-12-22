use tsrs_proof::cache::CertificateCache;
use tsrs_proof::compiler::ProofCompilerOptions;
use tsrs_proof::quality::{Coverage, Limits, with_limits};
use tsrs_proof::vc::{Mode, replay_certificate, verify_program};
use tsrs_proof::verify::{ProjectFile, verify_project_outcome_with_cache, verify_source};

#[test]
fn semantic_reuse_rebinds_proofs_but_public_replay_keeps_exact_provenance() {
    let root = std::env::temp_dir().join(format!("tsrs-semantic-{}", std::process::id()));
    let cache = CertificateCache::new(&root);
    let lib = "// @ensures result == a + 1\nexport function step(a:number):number{return a+1;}\n";
    let main = "import {step} from './lib';\n// @ensures result == 3\nexport function answer():number{return step(2);}\n// @ensures result == 5\nexport function unrelated():number{return 5;}\n";
    let run = |text: &str| {
        let files = [
            ProjectFile { path: "index.ts".into(), source: main.into() },
            ProjectFile { path: "lib.ts".into(), source: text.into() },
        ];
        let out = verify_project_outcome_with_cache(
            &files,
            "index.ts",
            Mode::Strict,
            &ProofCompilerOptions::default(),
            &cache,
        )
        .unwrap();
        assert!(!out.report.has_failures(), "{:?}", out.report);
        out
    };
    let first = run(lib);
    let i = first
        .program
        .functions
        .iter()
        .position(|f| f.source_name.as_deref() == Some("answer"))
        .unwrap();
    let old =
        cache.load(&first.program.functions[i], &first.program, Mode::Strict).unwrap().unwrap();
    let hits = cache.stats().hits;
    let moved = run(&format!("// offset change\n{lib}"));
    assert_eq!(cache.stats().hits - hits, 3);
    let caller = &moved.program.functions[i];
    assert!(replay_certificate(caller, &moved.program, Mode::Strict, &old).is_err());
    let fresh = cache.load(caller, &moved.program, Mode::Strict).unwrap().unwrap();
    replay_certificate(caller, &moved.program, Mode::Strict, &fresh).unwrap();
    let hits = cache.stats().hits;
    let changed = run(&lib.replace("return a+1", "return 1+a"));
    assert_eq!(cache.stats().hits - hits, 1);
    let serial = verify_program(&changed.program, Mode::Strict);
    let parallel = with_limits(Limits { jobs: 4, ..Limits::default() }, || {
        verify_program(&changed.program, Mode::Strict)
    });
    assert_eq!(serde_json::to_string(&serial).unwrap(), serde_json::to_string(&parallel).unwrap());
    assert_eq!(Coverage::measure(&changed.program, &parallel).contracted_verified, 3);
    cache.clear().unwrap();
    let _ = std::fs::remove_dir(root);
}

#[test]
fn solver_budget_exhaustion_cannot_pass() {
    if std::env::var_os("TSRS_PROOF_Z3").is_none() {
        return;
    }
    let source = "// @nonlinear\n// @ensures result >= 0\nexport function square(x:number):number{return x*x;}";
    let run = || verify_source("budget.ts", source, Mode::Strict).unwrap();
    let short = with_limits(Limits { timeout: 0, ..Limits::default() }, run);
    assert!(short.has_failures(), "{short:?}");
    let normal = with_limits(Limits { memory: Some(512), ..Limits::default() }, run);
    assert!(!normal.has_failures(), "{normal:?}");
}
