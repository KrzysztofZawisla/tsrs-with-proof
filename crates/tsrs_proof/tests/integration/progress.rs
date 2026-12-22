use tsrs_proof::{vc::Mode, verify::verify_source};
const SOURCE: &str = include_str!("../fixtures/progress.ts");

#[test]
fn settlement_matches_native_promises() {
    let host = include_str!("../../../../tools/proof-queue.mjs");
    let js = tsrs_proof::compiler::emit_js("progress.ts", SOURCE).unwrap();
    let cases = r"
        for(const order of [['left','right'],['right','left']]){
            if(await decide(taskQueue({order}),true)!==true) throw Error('fulfillment');
            if(await decide(taskQueue({order}),false).catch(e=>e)!==null) throw Error('rejection');
        }
        if(await firstWins(taskQueue())!==true)throw Error('locked');
        for(const events of [[],['slow','fast'],Array(5001).fill('slow')]) {
            const items=Array(5000);
            if(await consume(taskQueue({events}),items)!==true || items.length) throw Error('progress');
        }
        const a=[1,2],b=[1,2];
        if(emptyCalls(a)!==a||emptyLoop(b)!==b||a.length||b.length)throw Error('drain');
        const x={}, m=new Map();
        if(linkGraph(x,x)!==x||x.next!==x||remember(m,x,x)!==m||m.get(x)!==x)throw Error('alias');
    ";
    match std::process::Command::new("node")
        .args(["--input-type=module", "-e", &format!("{host}\n{js}\n{cases}")])
        .output()
    {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        Err(e) => panic!("{e}"),
        Ok(out) => assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr)),
    }
}

#[test]
fn induction_and_settlement_require_progress_on_every_path() {
    if std::env::var_os("TSRS_PROOF_Z3").is_none() {
        return;
    }
    let report = verify_source("progress.ts", SOURCE, Mode::Strict).unwrap();
    assert!(!report.has_failures(), "{report:?}");
    let facts = format!("{report:?}");
    for expected in [
        "@invariant items.length",
        "loop @decreases items.length",
        "@decreases a.length",
        "a.next === b",
        "m.has(k)",
    ] {
        assert!(facts.contains(expected), "{facts}");
    }
    let interface = SOURCE.split("// @collections").next().unwrap();
    for (from, to) in [
        ("pending.pop();", "pending.pop(); pending.push(null);"),
        ("items.pop();", "items.pop(); items.push(null);"),
        ("a.pop();", "a.pop(); a.push(null);"),
        ("a.next = b;", "a.next = b; a.next = a;"),
        ("q.rejectWhen(!accept)", "q.rejectWhen(accept)"),
        ("q.post(\"a\", () => { q.rejectWhen", "q.post(\"b\", () => { q.rejectWhen"),
    ] {
        let body = SOURCE.split("// @collections").find(|s| s.contains(from)).unwrap();
        let mutant = format!("{interface}// @collections{}", body.replace(from, to));
        let bad = verify_source("negative.ts", &mutant, Mode::Strict).unwrap();
        assert!(
            bad.has_failures() && format!("{bad:?}").contains("counterexample"),
            "{from}: {bad:?}"
        );
    }
}
