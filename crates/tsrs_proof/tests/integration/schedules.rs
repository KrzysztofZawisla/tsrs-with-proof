//! Schedule proofs and concrete traces.
use tsrs_proof::vc::Mode;
use tsrs_proof::verify::verify_source;

const SOURCE: &str = include_str!("../fixtures/schedules.ts");

#[test]
fn explicit_queue_obeys_fifo_and_unbounded_event_induction() {
    let source = SOURCE.replace("\r\n", "\n");
    let js = tsrs_proof::compiler::emit_js("schedules.ts", &source).unwrap();
    let cases = r"
        const a={}, b={}, cell={};
        const check=(v,expected)=>{if(v!==expected)throw Error('wrong identity or order');};
        for (const [order,expected] of [[['left','right'],b],[['right','left'],a]]) {
            check(race(taskQueue({order}),cell,a,b),expected);
            check(fanOut(taskQueue({order}),cell,a,b),expected);
            check(cell.current,expected);
            check(fanOut(taskQueue({order:[order[0],'sink',order[1],'sink']}),cell,a,b),expected);
            check(cell.current,expected);
        }
        check(priority(taskQueue(),cell),true);
        for(const events of [[],['second'],['first','second','first'],Array(5000).fill('second')]) {
            check(capturedEvents(taskQueue({events}),a,b),events.at(-1)==='second'?b:a);
            check(arbitraryEvents(taskQueue({events}),cell,a,b),events.at(-1)==='second'?b:a);
        }
        const tricky={
            get then() {
                cell.current=a;
                return (resolve,reject)=>queueMicrotask(()=>{reject(b);resolve(a);});
            }
        };
        check(await normalize(tricky,a).catch(e=>e),a);
        check(await normalize(Promise.resolve(b),a),true);
        check(await boundary(tricky,cell),true);
        check(cell.current,cell);
        check(await boundary({ get then(){throw a;} },cell),true);
        check(await boundary({then(done){setTimeout(()=>done(a),0);}},cell),true);
        check(await twoTurns(Promise.resolve(a),tricky,b),true);
    ";
    let module = include_str!("../../../../tools/proof-queue.mjs");
    match std::process::Command::new("node")
        .args(["--input-type=module", "-e", &format!("{module}\n{js}\n{cases}")])
        .output()
    {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        Err(e) => panic!("{e}"),
        Ok(out) => assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr)),
    }
    if std::env::var_os("TSRS_PROOF_Z3").is_none() {
        return;
    }
    let report = verify_source("schedules.ts", &source, Mode::Strict).unwrap();
    assert!(!report.has_failures(), "{report:?}");
    assert_eq!(report.functions.len(), 8);
    let declarations = source.split("// @collections").next().unwrap();
    let case = |name: &str| {
        format!(
            "{declarations}// @collections{}",
            source.split("// @collections").find(|s| s.contains(name)).unwrap()
        )
    };
    for (name, from, to, reason) in [
        (
            "function race(",
            "result === first || result === second",
            "result === first",
            "job[0].turn",
        ),
        (
            "function priority(",
            "recorded = cell.current === cell",
            "recorded = cell.current !== cell",
            "counterexample",
        ),
        (
            "function arbitraryEvents(",
            "cell.current = b;",
            "cell.current = null;",
            "counterexample",
        ),
        ("function boundary(", "alias.current = cell;", "", "counterexample"),
        ("function race(", "@modifies cell.current", "@pure", "counterexample"),
        ("function capturedEvents(", "selected = b;", "selected = null;", "counterexample"),
        ("function normalize(", "throw marker;", "throw reason;", "counterexample"),
        ("function fanOut(", "last = b;", "last = a;", "counterexample"),
    ] {
        let original = case(name);
        let mutant = original.replace(from, to);
        assert_ne!(original, mutant);
        let report = verify_source("negative.ts", &mutant, Mode::Strict).unwrap();
        assert!(report.has_failures() && format!("{report:?}").contains(reason), "{report:?}");
    }
    let no_inv = case("function arbitraryEvents(")
        .replace("// @invariant cell.current === a || cell.current === b", "");
    assert!(verify_source("no-inv.ts", &no_inv, Mode::Strict).unwrap_err().contains("@invariant"));
}

#[test]
fn isolated_queue_excludes_direct_eval_and_aliases() {
    let source = SOURCE.split("// @collections").next().unwrap();
    for (statement, reason) in [
        ("eval(source);", "direct eval"),
        ("const other = tasks;", "standalone"),
        ("if (source) tasks.post('x', () => { ok = false; });", "standalone"),
    ] {
        let input = format!(
            r"{source}
            // @collections
            // @schedule tasks
            // @requires opaqueCode(source)
            // @signals true
            // @ensures result
            function hidden(tasks: Tasks, source: string): boolean {{
                let ok = false;
                tasks.post('x', () => {{ ok = true; }});
                {statement}
                tasks.drain();
                return ok;
            }}"
        );
        let err = verify_source("hidden.ts", &input, Mode::Strict).unwrap_err();
        assert!(err.contains(reason), "{err}");
    }
}
