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
    verified(include_str!("../fixtures/protocol.ts"), 17);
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
        "ensures",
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
    verified(include_str!("../fixtures/induction.ts"), 3);
    rejected(
        r"// @nonlinear
    // @ensures result == 0
    function wrong(n: number): number {
        let i = 0;
        // @invariant i == 0
        while (i < n) { i++; }
        return i;
    }",
        "counterexample",
    );
    rejected(
        r"// @nonlinear
    // @total
    // @ensures result >= 0
    function stalled(): number {
        let i = 1;
        // @invariant i >= 0
        // @decreases i
        while (i > 0) { i = i; }
        return i;
    }",
        "counterexample",
    );
    rejected(
        r"// @nonlinear
    // @heap
    // @ensures result == 0
    function invalid(): number {
        const a = {value: 0, next: null};
        return (a.next as any).value;
    }",
        "counterexample",
    );
    rejected(nan, "counterexample");
    rejected(
        r"// @nonlinear
        // @ensures result >= 0
        function f(x: number, y: number): number { return x * y; }",
        "counterexample",
    );
}

#[test]
fn runtime_wrappers_preserve_native_protocols() {
    let source = include_str!("../fixtures/native.ts");
    let js = tsrs_proof::js::emit_runtime_js(
        "native.ts",
        source,
        &tsrs_proof::compiler::ProofCompilerOptions::default(),
    )
    .unwrap();
    assert!(js.contains("checked_interleave"));
    let harness = r"
        if (checked_iterators(3) !== 6) throw Error('sync');
        if (await checked_asyncCleanup() !== 3) throw Error('async');
        if (await checked_interleave() !== 1234) throw Error('scheduling');
        let rejected = false;
        try { checked_iterators(1); } catch (e) { rejected = /precondition/.test(e.message); }
        if (!rejected) throw Error('missing precondition');
    ";
    let output = std::process::Command::new("node")
        .args(["--input-type=module", "-e", &format!("{js}\n{harness}")])
        .output();
    match output {
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => {}
        Err(err) => panic!("{err}"),
        Ok(output) => {
            assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
        }
    }
}

#[test]
fn nested_jobs_run_after_the_await_continuation() {
    let source = include_str!("../fixtures/microtasks.ts");
    let options = tsrs_proof::compiler::ProofCompilerOptions {
        lib: vec!["esnext".into(), "dom".into()],
        ..Default::default()
    };
    let check = |text| {
        tsrs_proof::verify::verify_source_with_options("jobs.ts", text, Mode::Strict, &options)
            .unwrap()
    };
    let report = check(source);
    assert!(!report.has_failures(), "{report:?}");
    assert!(check(&source.replace("1234", "1243")).has_failures());
}

#[test]
fn differential_reaction_order() {
    use std::fmt::Write as _;
    let mut source = String::new();
    for (i, order) in ["a,b,c", "a,c,b", "b,a,c", "b,c,a", "c,a,b", "c,b,a"].iter().enumerate() {
        writeln!(
            source,
            r"// @ensures result == 1
        export async function case{i}(): Promise<number> {{
            const a = Promise.resolve(0).then(x => x + 1);
            const b = Promise.resolve(2).then(x => x + 1);
            const c = a.then(x => x + 1);
            return await Promise.race([{order}]);
        }}"
        )
        .unwrap();
    }
    source.push_str(r"
// @ensures result == 7
export async function nestedRace(): Promise<number> {
    return await Promise.race([Promise.any([Promise.reject(0), Promise.resolve(1)]), Promise.resolve(7)]);
}
// @ensures result == 3
export async function nestedAny(): Promise<number> {
    return await Promise.any([Promise.race([Promise.resolve(3)]), Promise.reject(0)]);
}
");
    let (program, report) =
        tsrs_proof::verify::verify_source_with_program("race.ts", &source, Mode::Strict).unwrap();
    assert!(!report.has_failures(), "{report:?}");
    let plain = tsrs_proof::compiler::emit_js("race.ts", &source).unwrap();
    let checked = tsrs_proof::js::emit_js(&program).unwrap();
    let run = |js: &str| {
        std::process::Command::new("node").args(["--input-type=module","-e",&format!("{js}\nconsole.log(await Promise.all([case0(),case1(),case2(),case3(),case4(),case5(),nestedRace(),nestedAny()]));")]).output()
    };
    let reference = match run(&plain) {
        Ok(out) => out,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return,
        Err(e) => panic!("{e}"),
    };
    let actual = run(&checked).unwrap();
    assert!(
        reference.status.success() && actual.status.success(),
        "{}",
        String::from_utf8_lossy(&actual.stderr)
    );
    assert_eq!(reference.stdout, actual.stdout);
}

#[test]
fn finite_identity_and_live_collections() {
    verified(include_str!("../fixtures/finite.ts"), 9);
    verified(include_str!("../fixtures/narrow.ts"), 2);
    rejected(
        r"// @finite
    // @ensures result == 1
    function stale(): number {
        const a: { child: { x: number } | null } = { child: { x: 1 } };
        const b = a;
        if (a.child != null) { b.child = null; return a.child!.x; }
        return 0;
    }",
        "live object",
    );
    rejected(
        "// @finite
    function f(x: number): number { return x; }",
        "boolean inputs",
    );
}

#[test]
fn bounded_specs_and_ghost_state() {
    verified(include_str!("../fixtures/specs.ts"), 2);
    verified(
        "// @ensures forall(i,0,0,i < 0) && !exists(j,2,2,j == 2)
    function f(): number { return 1; }",
        1,
    );
    rejected(
        "// @predicate bad(x) = x == y
    // @requires bad(x)
    function f(x: number): number {return x;}",
        "capture",
    );
    rejected(
        "// @ensures forall(i,0,257,i >= 0)
    function f(): number {return 1;}",
        "range",
    );
    rejected(
        "// @ensures result == 1
    function f(): number {
        // @ghost missing = 1
        return 1;
    }",
        "unknown ghost",
    );
    let source = "// @ensures forall(i,0,3,result > i)
    function f(): number {return 2;}";
    assert!(verify_source("q.ts", source, Mode::Strict).unwrap().has_failures());
    let program = tsrs_proof::lower::lower_source("q.ts", source).unwrap();
    let goals = tsrs_proof::lean::export(&program).unwrap();
    assert!(goals.contains("def goal_0_0 : Prop"));
    assert!(!goals.contains("sorry") && !goals.contains("axiom"));
}

#[test]
fn report_records_explicit_and_specialization_assumptions() {
    use tsrs_proof::verify::{trusted_base_report, verify_source_with_program};
    let source = "// @ensures result >= 0
    function f(x: number): number {
        // @assume x >= 0
        return x;
    }
    // @finite
    // @ensures result == 1
    function g(): number { return 1; }";
    let (program, report) = verify_source_with_program("trust.ts", source, Mode::Strict).unwrap();
    let base = trusted_base_report(&program, &report);
    assert!(base.functions[0].source_hash.is_some());
    assert!(base.functions[0].assumptions.iter().any(|s| s.starts_with("@assume")));
    assert!(base.functions[1].assumptions.iter().any(|s| s.starts_with("finite specialization")));
    rejected(
        "// @ensures result == 2
    function f(): number {
        // @ghost let saved = 1
        const saved = 2;
        return saved;
    }",
        "shadowed ghost name",
    );
}

#[test]
fn symbolic_collection_inputs() {
    let source = include_str!("../fixtures/collections.ts");
    let program = tsrs_proof::lower::lower_source("collections.ts", source).unwrap();
    assert!(tsrs_proof::js::emit_js(&program).unwrap_err().contains("static verification"));
    assert!(tsrs_proof::lean::export(&program).is_err());
    if std::env::var_os("TSRS_PROOF_Z3").is_none() {
        return;
    }
    verified(source, 18);
}

#[test]
fn collection_counterexamples() {
    rejected(
        "// @collections
    // @ensures forall(i, )
    function f(a: number[]): boolean {return true;}",
        "quantifier",
    );
    rejected(
        "// @collections
    // @ensures forall(i, i === i)
    function f(i: number): number {return i;}",
        "shadows",
    );
    rejected(
        "// @collections
    // @ensures result
    function f(a: number[]): boolean {return a.some(x => (a[0] = x) === 1);}",
        "operator",
    );
    if std::env::var_os("TSRS_PROOF_Z3").is_none() {
        return;
    }
    for src in [
        "// @collections
        // @requires !b.has(x)
        // @ensures !b.has(x)
        function f(a: Set<object>, b: Set<object>, x: object): void {a.add(x);}",
        "// @collections
        // @ensures result === x
        function f(m: Map<number,number>, x: number): number {m.set(x,x);return m.get(x)!;}",
        "// @collections
        // @ensures forall(i, i < 1000000)
        function f(a: unknown[]): number {return a.length;}",
        "// @collections
        // @ensures (0 in a)
        function f(a: unknown[]): void {delete a[0];}",
        "// @collections
        // @ensures result
        function f(a: unknown[]): boolean {return a.includes(undefined);}",
        "// @collections
        // @ensures result === 0
        function f(a: number[]): number {
            // @invariant a.length === 0
            while(a.length > 0) {a.pop();}
            return a.length;
        }",
    ] {
        rejected(src, "counterexample");
    }
}

#[test]
fn collection_witnesses_in_javascript() {
    let source = include_str!("../fixtures/collections.ts");
    let plain = tsrs_proof::compiler::emit_js("collections.ts", source).unwrap();
    let cases = r"
        const a = [], key = {}, other = {}, m = new Map(), s = new Set();
        const check = (v) => {if (!v) throw Error('failed collection witness')};
        check(writeFirst(a, a, key) === key && a[0] === key);
        check(put(m, m, key, undefined) && m.has(key) && !m.has(other));
        check(hasValue(m, undefined));
        check(keyIdentity(m, key, key) && !keyIdentity(m, key, other));
        check(empty(m) && !m.size);
        check(nested([m],m,key,s) === s);
        check(linkSelf(a) === a);
        check(zeroAndNan(s) && s.size === 2);
        check(remove(s, NaN) && !remove(s, NaN) && remove(s, -0));
        check(wrap(s).has(s));
        check(Object.is(roundTrip(a, -0), -0));
        check(hole(a) === 1 && !(0 in a) && !contains(a, undefined));
        check(allDefined(a) && member(a, undefined) && member([NaN], NaN));
        check(dynamic(a, 1000001, a) === a);
        const b = cloneSparse(a);
        check(b !== a && b.length === 1000002 && !(0 in b) && b[1000001] === a);
        check(drain(b) === b && b.length === 0);
    ";
    match std::process::Command::new("node")
        .args(["--input-type=module", "-e", &format!("{plain}\n{cases}")])
        .output()
    {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        Err(e) => panic!("{e}"),
        Ok(out) => assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr)),
    }
}

fn run_effects_js(js: &str, cases: &str) {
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
fn effects_order_and_proxy_identity() {
    let source = include_str!("../fixtures/finite-effects.ts");
    let (program, report) =
        tsrs_proof::verify::verify_source_with_program("finite-effects.ts", source, Mode::Strict)
            .unwrap();
    assert!(!report.has_failures(), "{report:?}");
    let cases = r"
        if(liveCallbacks() !== 371 || mapOrder() !== 139 || setOrder() !== 132 || proxyEffects() !== 215)
            throw Error('callback or proxy order');
    ";
    run_effects_js(&tsrs_proof::compiler::emit_js("finite-effects.ts", source).unwrap(), cases);
    run_effects_js(&tsrs_proof::js::emit_js(&program).unwrap(), cases);
    rejected(
        r"// @finite
    // @ensures result == 1
    function fail():number {
        const p = new Proxy({ x: 1 }, { set() { return false; } });
        p.x=2;
        return 1;
    }",
        "proxy set returned false",
    );
}

#[test]
fn effects_runtime_preserves_proxy_traces() {
    let js = tsrs_proof::js::emit_runtime_js(
        "proxy-runtime.ts",
        include_str!("../fixtures/proxy-runtime.ts"),
        &tsrs_proof::compiler::ProofCompilerOptions::default(),
    )
    .unwrap();
    run_effects_js(
        &js,
        r"
        const trace = [];
        const {proxy,revoke} = Proxy.revocable({value:0},{
            get(t,k,r){ trace.push('get'); return Reflect.get(t,k,r); },
            set(t,k,v,r){ trace.push('set'); return Reflect.set(t,k,v,r); },
            ownKeys(){ throw Error('unexpected enumeration'); }
        });
        if(checked_passThrough(proxy,7)!==7 || trace.join()!=='set,get') throw Error(trace);
        let caught=false;
        try { checked_passThrough(proxy,-1); } catch (e) {caught=/precondition/.test(e.message);}
        if(!caught || trace.length!==2) throw Error('read before precondition');
        revoke();
        caught=false;
        try {checked_passThrough(proxy,8);} catch(e){caught=e instanceof TypeError;}
        if(!caught) throw Error('revoked proxy did not throw');
    ",
    );
}

#[test]
fn effects_shared_graphs_and_calls() {
    let source = include_str!("../fixtures/effects.ts");
    let js = tsrs_proof::compiler::emit_js("effects.ts", source).unwrap();
    run_effects_js(
        &js,
        r"
        const root={value:1,next:null};
        root.next=root;
        if(throughCall(root,root,7)!==root || root.value!==7) throw Error('self');
        const other=cycle(root);
        if(other===root || other.next!==root || root.next!==other) throw Error('cycle');
        if(throughCall(root,other,9)!==other || root.value!==7 || other.value!==9) throw Error('alias');
        const a=[root,,root];
        overwrite(a,other);
        if(a[0]!==other || 1 in a || a[2]!==other) throw Error('sparse');
        const s=new Set([root]);
        if(!twice(s,root)) throw Error('calls');
        moveLast(s,root,other);
        if([...s][0]!==other || firstKey(new Map(),root,other)!==root) throw Error('order');
    ",
    );
    if std::env::var_os("TSRS_PROOF_Z3").is_none() {
        return;
    }
    verified(source, 8);
    let normalized = source.replace("\r\n", "\n");
    let prefix = normalized.split("// @collections\n// @ensures result !== root").next().unwrap();
    rejected(
        &prefix.replace("// @requires root.next === link", "// @requires root.next === null"),
        "counterexample",
    );
    rejected(
        r"// @collections
    // @requires a !== b
    // @ensures before(s, a, b)
    function wrong(s:Set<object>,a:object,b:object):void {
        s.clear();
        s.add(b);
        s.add(a);
    }",
        "counterexample",
    );
    rejected(
        r"// @collections
    // @ensures result == 1
    function loop(n:number):number {return loop(n);}",
        "recursive",
    );
}

#[test]
fn symbolic_proxy_invariants_and_native_results() {
    let source = include_str!("../fixtures/proxy-symbolic.ts");
    let js = tsrs_proof::compiler::emit_js("proxy-symbolic.ts", source).unwrap();
    run_effects_js(
        &js,
        r"
        const t = { touched: false };
        for(const x of [NaN, -0, Infinity, 37]) {
          if (!Object.is(traps(t,x), x) || !t.touched || 'value' in t) throw Error('get/set/has/delete');
          t.touched = false;
          if (!nested(t) || !t.touched) throw Error('nested traps');
          if (!meta(t) || !Object.isExtensible(t)) throw Error('meta');
          if (!descriptors(t,x) || !Object.is(t.value,x)) throw Error('descriptor');
          if (!Object.is(callable(x),x)) throw Error('callable');
        }
        if (dynamicTrap(t,'item',t)!==t || t.item!==t) throw Error('identity');
    ",
    );
    if std::env::var_os("TSRS_PROOF_Z3").is_none() {
        return;
    }
    verified(source, 6);
    for trap in [
        "ownKeys(){return ['x','x'];}",
        "isExtensible(){return false;}",
        "preventExtensions(){return true;}",
    ] {
        let op = trap.split('(').next().unwrap();
        let bad = format!(
            "// @collections\n// @ensures result\nfunction bad():boolean{{ const p=new Proxy({{}},{{{trap}}}); Reflect.{op}(p); return true; }}"
        );
        rejected(&bad, "counterexample");
    }
}

#[test]
fn induction_checks_call_edges_and_rechecks_dependencies() {
    let src = include_str!("../fixtures/inductive-effects.ts");
    let js = tsrs_proof::compiler::emit_js("rec.ts", src).unwrap();
    run_effects_js(
        &js,
        r"
        for (const n of [0,1,13,256,1025]) {
            const a=Array(n).fill(1), b=a.slice();
            if(drainAlias(a,a)!==a || a.length || evenStep(b)!==b || b.length) throw Error('recursion');
        }
    ",
    );
    if std::env::var_os("TSRS_PROOF_Z3").is_none() {
        return;
    }
    verified(src, 4);
    let broken = src.replace("items.pop();", "").replace("a.pop();", "");
    let report = verify_source("broken.ts", &broken, Mode::Strict).unwrap();
    assert!(
        report.functions.iter().all(|f| f.status == tsrs_proof::vc::FunctionStatus::Failed),
        "{report:?}"
    );
    let bad = src.replace("return oddStep(items);", "return items;");
    let report = verify_source("bad.ts", &bad, Mode::Strict).unwrap();
    for name in ["evenStep", "oddStep"] {
        assert!(
            report
                .functions
                .iter()
                .any(|f| f.name == name && f.status == tsrs_proof::vc::FunctionStatus::Failed),
            "{report:?}"
        );
    }
}

#[test]
fn live_iteration_with_mutations() {
    let src = include_str!("../fixtures/live-iteration.ts");
    let js = tsrs_proof::compiler::emit_js("live.ts", src).unwrap();
    run_effects_js(
        &js,
        r"
        const x={}, y={}, z={};
        const s=new Set([x,z]), m=new Map([[x,z],[z,y]]);
        replaceInPlace(s,x,y);
        if([...s][0]!==z || [...s][1]!==y) throw Error('order');
        const a=[x,,z]; appendOnce(a,y);
        if(a.length!==4 || a[3]!==y)throw Error('break');
        eraseSet(s); eraseMap(m); shrink(a);
        if(s.size || m.size || a.length) throw Error('delete');
    ",
    );
    if std::env::var_os("TSRS_PROOF_Z3").is_none() {
        return;
    }
    verified(src, 5);
    rejected(
        "// @collections
    // @ensures a.length === 0
    function wrong(a:number[]):void {
      // @invariant cursor === 0
      for (const x of a) { break; }
    }",
        "counterexample",
    );
}

#[test]
fn reentrant_proxies_and_nested_iteration() {
    let src = include_str!("../fixtures/reentrant.ts");
    let js = tsrs_proof::compiler::emit_js("reentrant.ts", src).unwrap();
    run_effects_js(
        &js,
        r"
        const t = { touched: false };
        for (const disable of [true,false]){
          if(revocation(t,disable)!==disable || t.touched===disable) throw Error('revocation');
        }
        t.touched=false;
        if(!reenter(t) || !t.touched) throw Error('cycle');
        for(const n of [0,1,7,128]){
          const box = { items: Array(n), done: false };
          if(!drainTrap(box) || box.items.length) throw Error('induction');
        }
        const key=Symbol('id'), other=Symbol('id');
        t[other]=42;
        if(symbolicKeys(t,key,other,t)!==t || t[other]!==42 || !symbolIdentity('id',key)) throw Error('symbol');
        const s=new Set([NaN,key,other,t]), a=[,t,key];
        const m=new Map([[key,t],[t,other]]);
        nestedMap(m);
        t.touched=false;
        if(!mutual(t) || !t.touched || m.size) throw Error('mutual and nested');
        nestedArrays(a); nestedSet(s);
        if(s.size || a.length) throw Error('nested');
    ",
    );
    if std::env::var_os("TSRS_PROOF_Z3").is_some() {
        verified(src, 9);
    }
}

#[test]
fn revoked_unsafe_cycles_and_invalid_symbol_lists() {
    if std::env::var_os("TSRS_PROOF_Z3").is_none() {
        return;
    }
    for body in [
        "const {proxy,revoke}=Proxy.revocable({ x: true },{}); revoke(); return proxy.x;",
        "const p=new Proxy({ x: true },{ get(t,k,r){ return Reflect.get(r,k); } }); return p.x;",
        "const p=new Proxy({},{ ownKeys(){ const k=Symbol(); return [k,k]; } }); Reflect.ownKeys(p); return true;",
        "const a: symbol=Symbol.for('a'); const b: symbol=Symbol.for('a'); return a!==b;",
    ] {
        rejected(
            &format!("// @collections\n// @ensures result\nfunction bad():boolean{{ {body} }}"),
            "counterexample",
        );
    }
    let src = include_str!("../fixtures/reentrant.ts");
    let drain = src.split("// @collections").find(|s| s.contains("function drainTrap(")).unwrap();
    rejected(&format!("// @collections{}", drain.replace("t.items.pop();", "")), "counterexample");
}

#[test]
fn induction_on_every_revocable_internal_method() {
    let source = include_str!("../fixtures/proxy-induction.ts");
    let js = tsrs_proof::compiler::emit_js("induction.ts", source).unwrap();
    run_effects_js(
        &js,
        r"
        for (const n of [0,1,17,93]) {
          for (const [op,value] of [
            [check_get,true],[check_set,true],[check_has,true],[check_deleteProperty,true],
            [check_setPrototypeOf,true],[check_getPrototypeOf,null],[check_isExtensible,true],
            [check_preventExtensions,false],[check_getOwnPropertyDescriptor,undefined],
            [check_defineProperty,true],[check_ownKeys,[]]
          ]) {
            const box = { items: Array(n) };
            const got = op(box);
            if(box.items.length || (Array.isArray(value) ? !Array.isArray(got) || got.length : got!==value))
              throw Error(op.name);
          }
        }
        if(!check_apply() || typeof check_construct() !== 'object') throw Error('callable');
    ",
    );
    if std::env::var_os("TSRS_PROOF_Z3").is_none() {
        return;
    }
    verified(source, 13);
    for name in ["check_set(", "check_apply(", "check_construct("] {
        let body = source.split("// @collections").find(|s| s.contains(name)).unwrap();
        // Keep the non-decreasing callable witness concrete. Both calls
        // supply exactly three arguments, so no quantified model is needed.
        let bad = body
            .replace("t.items.pop();", "")
            .replace("args.pop();", "")
            .replace("forall(i, 0, args.length, i in args)", "args.length === 3")
            .replace(", args);", ", [1, 2, 3]);");
        rejected(&format!("// @collections{bad}"), "counterexample");
    }
}

#[test]
fn proxy_abrupt_completions_preserve_heap_and_identity() {
    let src = include_str!("../fixtures/proxy-completions.ts");
    let js = tsrs_proof::compiler::emit_js("completions.ts", src).unwrap();
    run_effects_js(
        &js,
        r"
        for (const n of [0,1,19,128]) {
          const box = { items: Array(n), done: false, cleaned: false };
          if(!revokeAtEnd(box) || box.items.length) throw Error('revocation');
          if(!rethrowIdentity(box) || !box.cleaned || !box.done) throw Error('rethrow');
        }
        for(const x of [undefined,null,-0,NaN,{},Symbol('a'),new TypeError()]) {
          if(!Object.is(measuredThroughHelper(x),x) || !Object.is(captured(x),x) || !Object.is(override(x),x) || !Object.is(catchCall(x),x)) throw Error('identity');
          let caught=false;
          try { throwValue(x); } catch (e) { caught=Object.is(e,x); }
          if(!caught) throw Error('exception');
        }
        const arr=[1,2]; cleanup(arr); if(arr.length) throw Error('break');
        if(!descriptorInvariant() || !invalidKeys()) throw Error('invalid keys');
    ",
    );
    if std::env::var_os("TSRS_PROOF_Z3").is_none() {
        return;
    }
    verified(src, 10);
    for body in [
        "try { return true; } finally { throw 7; }",
        "try { throw {}; } catch (e) { throw e; }",
        "try { throw 1; } finally { return false; }",
        "const p=new Proxy({}, {has():boolean{throw 0;} }); return Reflect.has(p,'x');",
    ] {
        rejected(
            &format!("// @collections\n// @ensures result\nfunction bad():boolean{{ {body} }}"),
            "counterexample",
        );
    }
    rejected(
        "// @collections\n// @ensures false\n// @signals exception === 1\nfunction bad():never {throw 2;}",
        "counterexample",
    );
}

#[test]
fn dynamic_dispatch_prototypes_and_mutual_traps() {
    let source = include_str!("../fixtures/proxy-live.ts");
    let js = tsrs_proof::compiler::emit_js("proxy-live.ts", source).unwrap();
    run_effects_js(
        &js,
        r"
        const t = { value: {}, items: [] };
        for(const v of [undefined, null, 0, -0, NaN, Symbol('v'), t, {}]){
          if(!conditionalSwap(t,true) || conditionalSwap(t,false)) throw Error('branch');
          if(!symbolicAccessor('value') || symbolicAccessor('other')) throw Error('lookup');
          if(!sharedHandler(t,v) || !replaceDuringCall(t) || !handlerGetter(t)) throw Error('live handler');
          if(!Object.is(inheritedSetter(v),v) || !Object.is(viaProxy(v),v)) throw Error('accessor');
          if(!rewire(t,{ value: v, items: [] }) || !rewire(t,t) || !cycleError()) throw Error('prototype');
          if(!setterFailure(v)) throw Error('exception');
        }
        for(const n of [0,1,2,17,100,257]){
          t.items=Array(n);
          if(!pingPong(t) || t.items.length) throw Error('mutual induction');
          t.items=Array(n);
          if(!sharedInduction(t) || t.items.length) throw Error('shared induction');
        }
    ",
    );
    if std::env::var_os("TSRS_PROOF_Z3").is_none() {
        return;
    }
    verified(source, 12);
    let mut chain = String::from(
        "// @collections\n// @ensures result\nfunction deep():boolean { const p0 = { ok: true };",
    );
    for i in 1..=64 {
        use std::fmt::Write as _;
        write!(chain, "const p{i}=Object.create(p{});", i - 1).unwrap();
    }
    chain.push_str("return p64.ok; }");
    verified(&chain, 1);
    let mutual = source.split("// @collections").find(|s| s.contains("function pingPong")).unwrap();
    let prelude = source.split("// @collections").next().unwrap();
    for bad in [
        mutual.replacen("t.items.pop();", "", 1),
        mutual.replace(
            "t.items.pop();\n      return Reflect.has(a, k);",
            "return Reflect.has(a, k);",
        ),
        mutual.replace("return Reflect.has(a, k);", "return false;"),
    ] {
        rejected(&format!("{prelude}// @collections{bad}"), "counterexample");
    }
    for body in [
        "const h = { get(){ return true; } }; const p = new Proxy({x:false},h); h.get=()=>false; return p.x;",
        "const a=Object.create(null); const b=Object.create(a); return Reflect.setPrototypeOf(a,b);",
        "const a=Object.create({get x(){return false;}}); return a.x;",
    ] {
        rejected(
            &format!("// @collections\n// @ensures result\nfunction wrong():boolean{{ {body} }}"),
            "counterexample",
        );
    }
}

#[test]
fn prototype_inputs_descriptors_and_dispatch_effects() {
    let src = include_str!("../fixtures/prototype-graphs.ts");
    let js = tsrs_proof::compiler::emit_js("prototype-graphs.ts", src).unwrap();
    run_effects_js(
        &js,
        r"
        for(const v of [undefined,NaN,-0,{},Symbol('id')]){
          const shared = Object.create(null);
          shared.value=v;
          const a=Object.create(shared), b=Object.create(shared);
          if(!Object.is(inherit(a,shared),v)|| !sharedAncestor(a,b,shared,v) ||
             !sharedAncestor(a,a,shared,v)|| !noCycle(a) || !noCycle(shared))throw Error('graph');
        }
        if(!descriptorIdentity() || !permanent() || !protectedTraps()) throw Error('descriptor');
        for(const n of [0,1,18,150])if(!switchDuringDescent({ items: Array(n) }) || !removeOnThrow({ items: Array(n) }) || !changeAtBase({ items: Array(n) }))throw Error('dispatch');
    ",
    );
    if std::env::var_os("TSRS_PROOF_Z3").is_none() {
        return;
    }
    verified(src, 9);
    let change = src
        .split("interface Bag")
        .nth(1)
        .unwrap()
        .split("// @collections\n// @ensures result\nexport function descriptorIdentity")
        .next()
        .unwrap();
    for bad in [
        change.replace("this.has = fallback.has;", ""),
        change.replace("return before && !after;", "return before && after;"),
    ] {
        rejected(&format!("interface Bag{bad}"), "counterexample");
    }
    rejected(
        "// @collections
    // @ensures result
    function wrong(): boolean {
        const t=Object.create(null);
        Object.defineProperty(t,'x',{get(){return 1;}});
        return Reflect.deleteProperty(t,'x');
    }",
        "counterexample",
    );
}

#[test]
fn deeply_forwarded_prototypes_keep_receiver() {
    use std::fmt::Write as _;
    let mut src = String::from(
        "// @collections\n// @ensures sameValue(result,x)\nexport function deep(x:unknown):unknown {const o0={get value():unknown{return this.data;},data:0 as unknown};",
    );
    for i in 1..=64 {
        let handler = if i % 2 == 0 { "{get(t,k,r){return Reflect.get(t,k,r);}}" } else { "{}" };
        write!(src, "const p{i}=new Proxy(o{},{handler});const o{i}=Object.create(p{i});", i - 1)
            .unwrap();
    }
    src.push_str("o64.data=x; return o64.value;}");
    let js = tsrs_proof::compiler::emit_js("deep.ts", &src).unwrap();
    run_effects_js(&js, "const ref={}; if(deep(ref)!==ref)throw Error('receiver');");
    if std::env::var_os("TSRS_PROOF_Z3").is_some() {
        verified(&src, 1);
    }
}

#[test]
fn open_prototype_and_handler_effects() {
    let src = include_str!("../fixtures/open-effects.ts");
    let js = tsrs_proof::compiler::emit_js("open-effects.ts", src).unwrap();
    run_effects_js(
        &js,
        r"
        const x={}, token={}, parent={value: token};
        if(relink(x,parent)!==token || Object.getPrototypeOf(x)!==parent) throw Error('relink');
        if(!rejectCycle(x,Object.create(x)) || Object.getPrototypeOf(x)!==parent) throw Error('cycle');
        if(!detach(x) || Object.getPrototypeOf(x)!==null) throw Error('detach');
        const t={x:0};
        if(trapGetter(t,()=>()=>42)!==t || trapGetter(t,()=>{throw token;})!==t) throw Error('handler lookup');
        if(!installOnThrow({items:[1,2]})) throw Error('fresh on throw');
        if(!unknownTrap(t,{ get(target){target.x++;throw target;} }) || t.x!==1) throw Error('trap');
        if(!unknownTrap(t,{}) || !unknownGetter(()=>token) || !unknownGetter(()=>{throw token;})) throw Error('getter');
        const o={set x(v){if(v===this)t.x++; throw v;}};
        if(unknownWrite(o)!==o || t.x!==2) throw Error('setter');
        for(const n of [0,1,100]) if(!install({items:Array(n)})) throw Error('fresh function');
    ",
    );
    if std::env::var_os("TSRS_PROOF_Z3").is_none() {
        return;
    }
    verified(src, 9);
    let case = |name: &str| src.split("// @collections").find(|s| s.contains(name)).unwrap();
    let relink = case("function relink(");
    rejected(
        &format!(
            "// @collections{}",
            relink.replace("prototypeOf(x) === p", "prototypeOf(x) === old(prototypeOf(x))")
        ),
        "counterexample",
    );
    let trap = case("function unknownTrap(");
    rejected(
        &format!(
            "// @collections{}",
            trap.replace("@ensures result", "@ensures sameValue(t.x, old(t.x))")
        ),
        "counterexample",
    );
    rejected(
        &format!("// @collections{}", trap.replace("return alias === t;", "return false;")),
        "counterexample",
    );
    let install = case("function install(");
    for bad in [
        install.replace("previous !== current", "previous === current"),
        install.replace("this.get = () => t;", "this.get = () => t; this.get = previous;"),
        install.replace("first !== last", "first === last"),
    ] {
        rejected(
            &format!("interface Bag {{ items: unknown[] }}\n// @collections{bad}"),
            "counterexample",
        );
    }
}

#[test]
fn shared_closures_and_external_footprints() {
    let source = include_str!("../fixtures/shared-closures.ts");
    let js = tsrs_proof::compiler::emit_js("shared-closures.ts", source).unwrap();
    run_effects_js(
        &js,
        r"
        const token={}, a={x: 1,y: token}, b={x: 2,y: token};
        for(const n of [0,1,25]){
            if(!multi({items:Array(n)},token))throw Error('shared cell');
            for(const fail of [true,false])if(!branchSites({items:Array(n)},fail))throw Error('site');
        }
        for(const flag of [false,true])if(!joinedCell({x: token},a,b,flag))throw Error('join');
        if(!sharedAccessor(a,b))throw Error('unwind');
        if(framedGet(a,{get(){return token;}},token)!==token || a.x!==1)throw Error('read');
        if(!framedThrow(a,()=>{a.x=token;throw token;},token)||a.x!==token||a.y!==token)throw Error('throw');
        const o={set key(v){v.x=0;b.x=3;}};
        if(!framedWrite(o,a,b)||a.x!==0||b.x!==3||a.y!==token||b.y!==token)throw Error('writes');
    ",
    );
    if std::env::var_os("TSRS_PROOF_Z3").is_none() {
        return;
    }
    verified(source, 7);
    let case = |name: &str| source.split("// @collections").find(|s| s.contains(name)).unwrap();
    let multi = case("function multi(");
    let bag = "interface Bag { items: unknown[] }\n// @collections";
    for bad in [
        multi.replace("first !== last", "first === last"),
        multi.replace("shared = value;", "shared = false;"),
        multi.replace("get\", 2", "get\", 1"),
        multi.replace("shared = t;", "shared = false;"),
        case("function branchSites(").replace("get\", 1", "get\", 2"),
    ] {
        rejected(&format!("{bag}{bad}"), "counterexample");
    }
    rejected(&format!("{bag}{}", multi.replace("get\", 2", "get\"")), "ambiguous fresh trap site");
    let pair = "interface Pair { x: unknown; y: unknown }\n// @collections";
    let write = case("function framedWrite(");
    rejected(&format!("{pair}{}", write.replace("a.y", "a.x")), "counterexample");
    let throw = case("function framedThrow(");
    rejected(
        &format!("{pair}{}", throw.replace("alias.x === token", "alias.x !== token")),
        "counterexample",
    );
    let get = case("function framedGet(");
    rejected(
        &format!(
            "// @collections{}",
            get.replace("externalReadsOnly(h, \"get\")", "externalReadsOnly(h, \"has\")")
        ),
        "counterexample",
    );
}

#[test]
fn escaping_frames_and_checked_effects() {
    let src = include_str!("../fixtures/frame-effects.ts");
    let js = tsrs_proof::compiler::emit_js("frame-effects.ts", src).unwrap();
    run_effects_js(
        &js,
        r"
        const token={};
        for(const n of [0,1,3,200]){
            const bag=()=>({items:Array(n)});
            if(!escapeFrame(bag(),token))throw Error('shared frame');
            if(!escapedThrow(bag()))throw Error('exception');
            if(!separateFrames(bag(),token))throw Error('separate locations');
            if(!history(bag()))throw Error('closure chain');
        }
        const t={x: 0,y: token};
        if(!verifyCallbacks(t)||t.x!==t||t.y!==token)throw Error('source effects');
    ",
    );
    if std::env::var_os("TSRS_PROOF_Z3").is_none() {
        return;
    }
    verified(src, 8);
    let case = |name: &str| src.split("// @collections").find(|s| s.contains(name)).unwrap();
    let shared = case("function escapeFrame(");
    let separate = case("function separateFrames(");
    for bad in [
        shared.replace("second === token", "second !== token"),
        shared.replace("cell = v;", "cell = false;"),
        shared.replace("cell: unknown = t;", "cell: unknown = false;"),
        separate.replace("\"set\", 1, 2", "\"set\", 1, 1"),
        case("function history(").replace("older !== current", "older === current"),
    ] {
        rejected(
            &format!("interface Bag {{items: unknown[]}}\n// @collections{bad}"),
            "counterexample",
        );
    }
    let get = case("function checkedGet(");
    let fail = case("function checkedFailure(");
    for bad in [
        get.replace("target.x = target;", "target.y = target; target.x = target;"),
        get.replace("target.x = target;", "target.x = false;"),
        fail.replace("target.x = target;", "target.y = target;"),
        fail.replace("throw target;", "throw false;"),
        get.replace("externalStores(target, \"x\", target)", "externalReadsOnly()"),
    ] {
        rejected(
            &format!("interface Pair {{ x:unknown; y:unknown }}\n// @collections{bad}"),
            "counterexample",
        );
    }
}

#[test]
fn generated_methods_open_fields_and_structural_chains() {
    let src = include_str!("../fixtures/generated-chains.ts");
    let js = tsrs_proof::compiler::emit_js("generated-chains.ts", src).unwrap();
    run_effects_js(
        &js,
        r"
        const token={}, key=Symbol(), h=Object.create(null);
        for(let i=0;i<1000;i++)h[Symbol()]=i;
        const bag=n=>({items:Array(n),x: NaN,y: token});
        const t=bag(0);
        if(!generated(t,'x')||computed(t,'y')!==token||!Object.is(computed(t,'x'),NaN))throw Error('Function');
        if(generatedWrite(t,token)!==token || t.x!==token)throw Error('strict write');
        if(!fieldTable(t,key,token)||!openTable(t,h,key)||h[key]!==t)throw Error('fields');
        for(const n of [0,1,7,200]){
            if(!tailChain(bag(n))||!chained(bag(n))||!unwindChain(bag(n)))throw Error('chain');
            if(!growing(bag(n))||regenerated(bag(n),'y')!==token)throw Error('induction');
        }
    ",
    );
    if std::env::var_os("TSRS_PROOF_Z3").is_none() {
        return;
    }
    verified(src, 10);
    let case = |name: &str| src.split("// @collections").find(|s| s.contains(name)).unwrap();
    let prefix = format!("{}// @collections", src.split("// @collections").next().unwrap());
    let chain = case("function chained(");
    let computed = case("function computed(");
    for bad in [
        chain.replace("t.x = v;", "t.y = v;"),
        chain.replace("return v;", "return false;"),
        chain.replace("t.x = t; return t;", "t.x = t; return false;"),
        case("function unwindChain(").replace("throw e;", "throw false;"),
        case("function regenerated(").replace("before !== after", "before === after"),
        computed.replace("// @requires isIdentifierKey(field)", ""),
        case("function fieldTable(").replace("saved !== next", "saved === next"),
        case("function fieldTable(").replace(
            "const direct = alias[other]();",
            "delete alias[other]; const direct = alias[other]();",
        ),
    ] {
        rejected(&format!("{prefix}{bad}"), "counterexample");
    }
    verified(&format!("{prefix}{}", chain.replace("previous!(t, k, r)", "previous!(t, k, t)")), 1);
    rejected(
        &format!("{prefix}{}", case("function generatedWrite(").replace("'use strict'; ", "")),
        "unsupported generated function body",
    );
    let generated = case("function generated(");
    rejected(
        &format!("{prefix}{}", generated.replace("return t.x;", "return field;")),
        "unsupported generated function body",
    );
}

#[test]
fn dynamic_calls_and_cycle_obligations() {
    let src = include_str!("../fixtures/dynamic-calls.ts");
    let js = tsrs_proof::compiler::emit_js("dynamic-calls.ts", src).unwrap();
    run_effects_js(
        &js,
        r"
    const token = {};
    const bag = n => ({items: Array(n), x: null});
    for (const n of [0, 1, 2, 7, 100]) {
      if (!transformed(bag(n))) throw Error('transformed');
      if (!cyclic(bag(n))) throw Error('cyclic');
      if (!mutual(bag(n))) throw Error('mutual');
    }
    const t = bag(0);
    const value = lexical(t, token, 'cell = other; t.x = cell; cell');
    if (value !== token || t.x !== token) throw Error('lexical');
    if (!evalThrow(t) || nonString(t) !== t) throw Error('eval');
    if (!unknownEval('throw 42') || !unknownEval('let v=1; v+1;')) throw Error('unknownEval');
    if (!unknownFunction('t.x=t;throw t', t) || t.x !== t) throw Error('unknownFunction');
    if (!unknownFunction('return )', t)) throw Error('syntax');
    if (arithmetic(3) !== 7) throw Error('arithmetic');
 ",
    );
    if std::env::var_os("TSRS_PROOF_Z3").is_none() {
        return;
    }
    verified(src, 9);
    let case = |name: &str| src.split("// @collections").find(|s| s.contains(name)).unwrap();
    let p = "interface Bag { items: unknown[]; x: unknown }\n// @collections";
    let cyclic = case("function cyclic(");
    let mutual = case("function mutual(");
    let chain = case("function transformed(");
    for bad in [
        cyclic.replace("t.items.pop();", ""),
        cyclic
            .replace("      previous = this.get;", "")
            .replace("let previous = this.get;", "let previous = this.get; previous = this.get;"),
        mutual.replace("obj.items.pop();", ""),
        mutual.replace("return !answer;", "return answer;"),
        chain.replace("previous!(obj, \"inside\", obj)", "previous!(obj, Symbol(), obj)"),
        chain.replace("v === \"inside\" || v === obj", "v === obj"),
        case("function lexical(").replace("return proxy.x;", "return t;"),
        case("function unknownFunction(")
            .replace("@ensures result", "@ensures sameValue(t.x, old(t.x))"),
        case("function unknownEval(").replacen("return true;", "return false;", 1),
    ] {
        rejected(&format!("{p}{bad}"), "counterexample");
    }
    rejected(
        &format!("{p}{}", cyclic.replace("// @decreases t.items.length", "")),
        "cyclic predecessor requires @decreases",
    );
}

#[test]
fn proof_quality_frames_and_jobs() {
    let source = include_str!("../fixtures/proof-quality.ts");
    let js = tsrs_proof::compiler::emit_js("quality.ts", source).unwrap();
    run_effects_js(
        &js,
        r"
        const a={value:null,owner:null};
        a.owner=a;
        if(store(a,a)!==a || a.value!==a || owner(a)!==a) throw Error('identity');
        if(await reactions()!==123456 || await propagation()!==12) throw Error('order');
        if(await lostUpdate()!==1) throw Error('lost update');
        if(count(7)!==7 || square(-4)!==16) throw Error('number');
    ",
    );
    let jobs = source.split_once("// @ensures result == 123456").unwrap().1;
    rejected(&format!("// @ensures result == 123546{jobs}"), "ensures");
    let lost = jobs.rsplit_once("// @ensures result == 1").unwrap().1;
    rejected(&format!("// @ensures result == 2{lost}"), "ensures");
    let impossible = "// @requires x > 0 && x < 0\n// @ensures result == 123\nfunction f(x: number):number{return x;}";
    let report = verify_source("test.ts", impossible, Mode::Strict).unwrap();
    assert!(report.has_failures());
    assert!(report.functions[0].warnings.iter().any(|w| w.contains("vacuous")), "{report:?}");
    if std::env::var_os("TSRS_PROOF_Z3").is_none() {
        return;
    }
    let report = verify_source("quality.ts", source, Mode::Strict).unwrap();
    assert!(!report.has_failures(), "{report:?}");
    let count = report.functions.iter().find(|f| f.name == "count").unwrap();
    for clause in ["@invariant", "@decreases", "@ensures"] {
        assert!(count.warnings.iter().any(|w| w.contains(clause)), "{count:?}");
    }
    let frame = source.split("// @nonlinear").next().unwrap();
    for (from, to) in [
        ("// @requires a === alias", "// @requires a !== alias"),
        ("@reads a.value", "@reads a.owner"),
        ("@modifies a.value", "@modifies a.owner"),
        ("@preserves a.owner", "@preserves a.value"),
        ("return a.owner;", "a.owner = a; return a.owner;"),
        ("@invariant a.owner === a", "@invariant a.value !== a"),
    ] {
        rejected(&frame.replace(from, to), "counterexample");
    }
    let bad = frame
        .replace("return a.owner;", "return a.value;")
        .replace("@reads a.owner", "@reads a.value");
    rejected(&bad, "a.value = ");
    rejected(&frame.replace("a === alias", "a !== a"), "vacuous proof");
    rejected(&format!("// @nonlinear\n{impossible}"), "vacuous proof");
    rejected(
        "// @nonlinear\n// @ensures result > 0\nfunction f(x:number):number{return x;}",
        "x = ",
    );
    rejected(
        &source.split("// @ensures result == 123456").next().unwrap().replace("i + 1", "i - 1"),
        "counterexample",
    );
}

#[test]
fn graph_effects_inference_and_assimilation() {
    let source = include_str!("../fixtures/graph-effects.ts");
    let js = tsrs_proof::compiler::emit_js("graph-effects.ts", source).unwrap();
    run_effects_js(
        &js,
        r"
        const root = {}, link = {}, map = new Map(), set = new Set(), a = [null];
        root.next = link;
        link.next = root;
        if(nested(root)!==link || link.payload!==link || root.next!==link) throw Error('nested');
        if(element(a,0)!==a || a[0]!==a || keyed(root, Symbol())!==root) throw Error('slots');
        if(!collections(map,set,link) || !set.has(link) || map.get(link)!==set) throw Error('collections');
        if(maximum(-3,4)!==4 || down(3)!==0 || flag(false)) throw Error('inference');
        if(await assimilate()!==1234 || await rejectedThenable()!==12) throw Error('thenable');
    ",
    );
    let jobs = source
        .split_once("// @ensures result == 1234")
        .unwrap()
        .1
        .split("// @nonlinear")
        .next()
        .unwrap();
    rejected(&format!("// @ensures result == 1324{jobs}"), "ensures");
    if std::env::var_os("TSRS_PROOF_Z3").is_none() {
        return;
    }
    let report = verify_source("graph-effects.ts", source, Mode::Strict).unwrap();
    assert!(!report.has_failures(), "{report:?}");
    assert_eq!(report.functions.len(), 10);
    for (name, clause) in [
        ("maximum", "result >= old(a)"),
        ("maximum", "result >= old(b)"),
        ("down", "result <= 0"),
        ("flag", "result == old(a)"),
    ] {
        assert!(
            report
                .functions
                .iter()
                .find(|f| f.name == name)
                .unwrap()
                .warnings
                .iter()
                .any(|w| w.contains(clause)),
            "{report:?}"
        );
    }
    let normalized = source.replace("\r\n", "\n");
    let (nested, rest) = normalized.split_once("// @collections\n// @requires isIndex").unwrap();
    rejected(
        &nested.replace("@modifies root.next.payload", "@modifies root.payload"),
        "counterexample",
    );
    let element = rest.split("// @collections").next().unwrap();
    rejected(
        &format!(
            "// @collections\n// @requires isIndex{}",
            element.replace("@modifies a[i]", "@modifies a[0]")
        ),
        "counterexample",
    );
    let collections =
        source.split_once("// @modifies m, s").unwrap().1.split("// @nonlinear").next().unwrap();
    rejected(&format!("// @collections\n// @modifies m{collections}"), "counterexample");
    rejected(&format!("// @collections\n// @pure{collections}"), "counterexample");
    rejected(&format!("// @collections\n// @preserves s{collections}"), "counterexample");
}

#[test]
fn scalar_reachability_during_inference() {
    if std::env::var_os("TSRS_PROOF_Z3").is_none() {
        return;
    }
    let source = r"// @nonlinear
// @requires a >= 0
function unreachableBranch(a:number):number{
    if(a<0){
        // @assert a > 0
        return 0;
    }
    return a;
}";
    let report = verify_source("unreachable.ts", source, Mode::Strict).unwrap();
    assert!(!report.has_failures(), "{report:?}");
    assert!(
        report.functions[0].warnings.iter().any(|w| w.contains("unreachable path")),
        "{report:?}"
    );
    rejected(&source.replace("a >= 0", "a >= 0 && a < 0"), "vacuous inference");
}
