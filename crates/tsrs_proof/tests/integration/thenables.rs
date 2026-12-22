use tsrs_proof::compiler::{ProofCompilerOptions, emit_js_with_options};
use tsrs_proof::vc::Mode;
use tsrs_proof::verify::verify_source_with_options;

#[test]
fn conditional_thenable_snapshots_the_decision_before_reactions() {
    let source = r"// @ensures (old(flag) => result == 1) && (!old(flag) => result == 2)
export async function choose(flag:boolean):Promise<number> {
    let state = 0;
    const obj = { then(ok:any, fail:any) { if(flag) ok(1); else fail(2); } };
    Promise.resolve(obj as any).then(() => { state = 1; }, () => { state = 2; });
    Promise.resolve(0).then(() => { flag = !flag; });
    await 0;
    await 0;
    return state;
}";
    let check = |s: &str| {
        verify_source_with_options("choice.ts", s, Mode::Strict, &ProofCompilerOptions::default())
            .unwrap()
    };
    let result = check(source);
    assert!(!result.has_failures(), "{result:?}");
    assert!(check(&source.replace("ok(1)", "fail(1)")).has_failures());
}

#[test]
fn symbolic_thenable_payload_and_ignored_arguments() {
    let src = r"// @ensures result == 1
export async function f(x:number):Promise<number> {
    let state = 0;
    const obj = { tag: 4, then(ok:any, fail:any) { ok(x, 2); fail(x); }, valid: true };
    Promise.resolve(obj as any).then(() => { state = 1; }, () => { state = 2; });
    await 0;
    await 0;
    return state;
}";
    let check = |s: &str| {
        verify_source_with_options("local.ts", s, Mode::Strict, &ProofCompilerOptions::default())
    };
    let result = check(src).unwrap();
    assert!(!result.has_failures(), "{result:?}");
    assert!(check(&src.replace("ok(x, 2)", "ok(x, state++)")).is_err());
    assert!(check(&src.replace("ok(x, 2)", "fail(x, 2)")).unwrap().has_failures());
}

#[test]
fn thenable_jobs_preserve_identity_and_order() {
    let source = include_str!("../fixtures/thenables.ts");
    let options =
        ProofCompilerOptions { lib: vec!["esnext".into(), "dom".into()], ..Default::default() };
    let check =
        |source: &str| verify_source_with_options("thenables.ts", source, Mode::Strict, &options);
    let report = check(source).unwrap();
    assert!(!report.has_failures(), "{report:?}");
    assert_eq!(report.functions.len(), 8);
    for expected in [12_345_678, 123_456, 123, 1134, 12345, 30] {
        let mutant = source
            .replace("\r\n", "\n")
            .replace(&format!("result == {expected}\n"), "result == 9\n");
        assert!(check(&mutant).unwrap().has_failures(), "{mutant}");
    }
    let js = emit_js_with_options("thenables.ts", source, &options).unwrap();
    let cases = r"
        if (await deferred() !== 12345678 || await adopted() !== 123456 ||
            await getterThrows() !== 123 || await independent() !== 1134 ||
            await delayedRace() !== 123 || await waiting() !== 12345 ||
            await suspendedMethod() !== 123456 || await forwardNonCallable() !== 30) throw Error('thenable FIFO mismatch');
    ";
    match std::process::Command::new("node")
        .args(["--input-type=module", "-e", &format!("{js}\n{cases}")])
        .output()
    {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        Err(e) => panic!("{e}"),
        Ok(out) => assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr)),
    }
}

#[test]
fn reject_pending_cyclic_or_unobserved_thenables() {
    for (body, reason) in [
        ("done(item);", "cyclic thenable adoption"),
        ("queueMicrotask(async () => { await 0; throw 7; });", "pending microtasks"),
        ("", "unresolved thenable"),
        ("queueMicrotask(() => done(0));", "pending microtasks"),
        ("queueMicrotask(() => { throw 7; });", "unsupported asynchronous throw"),
        ("done(0); done(trace = 5);", "late settlement argument"),
    ] {
        let source = format!(
            r"// @ensures result == 1
export async function f(): Promise<number> {{
  let trace = 0;
  const item = {{ then(done:any) {{ {body} }} }};
  Promise.resolve(item as any).then(() => {{ trace = 1; }});
  await 0;
  await 0;
  return trace;
}}"
        );
        let options =
            ProofCompilerOptions { lib: vec!["esnext".into(), "dom".into()], ..Default::default() };
        let result = verify_source_with_options("pending.ts", &source, Mode::Strict, &options);
        let message = match result {
            Ok(report) => {
                assert!(report.has_failures(), "{report:?}");
                format!("{report:?}")
            }
            Err(msg) => msg,
        };
        assert!(message.contains(reason), "{message}");
    }
}
