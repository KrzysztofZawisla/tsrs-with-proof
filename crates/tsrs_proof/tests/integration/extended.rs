use tsrs_proof::vc::Mode;
use tsrs_proof::verify::verify_source;

fn verified(source: &str, count: usize) {
    let report = verify_source("extended.ts", source, Mode::Strict).unwrap();
    assert!(!report.has_failures(), "{report:?}");
    assert_eq!(report.functions.len(), count);
}

fn rejected(source: &str, reason: &str) {
    let error = match verify_source("extended.ts", source, Mode::Strict) {
        Ok(report) => {
            assert!(report.has_failures(), "{report:?}");
            format!("{report:?}")
        }
        Err(error) => error,
    };
    assert!(error.contains(reason), "{error}");
}

#[test]
fn heap_aliases_and_cycles() {
    verified(include_str!("../fixtures/heap.ts"), 5);
}

#[test]
fn iterator_and_promise_handles() {
    verified(include_str!("../fixtures/protocol.ts"), 11);
}

#[test]
fn invalid_heap_and_iterator_access() {
    rejected(
        r"async function* sequence() { yield 1; }
        // @ensures result == 1
        function f(): number {
            const it = sequence();
            it.next();
            return 1;
        }",
        "must be awaited",
    );
    rejected(
        r"// @heap
        // @ensures result == 1
        function missing(): number {
            const a = { value: 1 };
            const b = { other: 2 };
            return (b as any).value;
        }",
        "bounds",
    );
    rejected(
        r"interface Link { value: number; next: Link | null }
        // @heap
        // @ensures result == 1
        function f(): number {
            const a: Link = { value: 1, next: null };
            return a.next!.value;
        }",
        "bounds",
    );
    rejected(
        r"function* sequence() { yield 1; return 2; }
        // @ensures result == 2
        function f(): number {
            const it = sequence();
            it.next();
            it.next();
            const end = it.next();
            return end.value;
        }",
        "bounds",
    );
}

#[test]
fn pending_callback_is_not_an_immediate_winner() {
    rejected(
        r"// @ensures result == 1
        async function f(): Promise<number> {
            const p = Promise.resolve(1).then(x => x);
            return await Promise.race([p, Promise.resolve(2)]);
        }",
        "already settled",
    );
}

#[test]
fn external_solver_verdicts() {
    let nan = r"// @ieee754
        // @ensures result == x
        function f(x: number): number { return x; }";
    if std::env::var_os("TSRS_PROOF_Z3").is_none() {
        rejected(nan, "TSRS_PROOF_Z3");
        return;
    }
    verified(include_str!("../fixtures/solver.ts"), 8);
    rejected(nan, "counterexample");
    rejected(
        r"// @nonlinear
        // @ensures result >= 0
        function f(x: number, y: number): number { return x * y; }",
        "counterexample",
    );
}
