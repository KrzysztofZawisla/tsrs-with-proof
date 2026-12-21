use tsrs_proof::lower::lower_source;
use tsrs_proof::vc::{FunctionStatus, Mode, verify_program};
use tsrs_proof::verify::{format_report, verify_source};

const BASIC: &str = include_str!("../fixtures/basic.ts");
const STRICT: &str = include_str!("../fixtures/strict.ts");
const TRUSTED: &str = include_str!("../fixtures/trusted.ts");
const BAD: &str = include_str!("../fixtures/bad.ts");
const UNSUPPORTED: &str = include_str!("../fixtures/unsupported.ts");
const FOROF: &str = include_str!("../fixtures/forof.ts");
const ASYNC: &str = include_str!("../fixtures/async.ts");

#[test]
fn basic_fixture_verifies() {
    let report =
        verify_source("basic.ts", BASIC, Mode::Gradual).expect("basic fixture should lower");
    assert!(!report.has_failures(), "{}", format_report(&report));
    assert_eq!(report.verified_count(), 547);
    assert_eq!(report.failed_count(), 0);
    let sum =
        report.functions.iter().find(|function| function.name == "sum").expect("sum function");
    assert_eq!(sum.status, FunctionStatus::Verified);
    assert!(sum.obligations.iter().any(|obligation| obligation.name == "loop-invariant"));
    assert!(sum.obligations.iter().any(|obligation| obligation.name == "loop-decreases"));
    let divide = report
        .functions
        .iter()
        .find(|function| function.name == "divide")
        .expect("divide function");
    assert!(divide.obligations.iter().any(|obligation| obligation.name == "division-by-zero"));
    assert!(report.core.iter().any(|core| core.function == "sign" && core.verified));
    assert!(report.core.iter().any(|core| core.function == "choose" && core.verified));
    assert!(report.core.iter().any(|core| core.function == "isPositive" && core.verified));
    let assumed = report
        .functions
        .iter()
        .find(|function| function.name == "assumed")
        .expect("assumed function");
    assert_eq!(assumed.status, FunctionStatus::Verified);
    assert!(assumed.axioms.iter().any(|axiom| axiom.contains("assume:")));
}

#[test]
fn forof_fixture_verifies() {
    let report =
        verify_source("forof.ts", FOROF, Mode::Gradual).expect("forof fixture should lower");
    assert!(!report.has_failures(), "{}", format_report(&report));
    assert_eq!(report.verified_count(), 67);
    assert_eq!(report.failed_count(), 0);
}

#[test]
fn async_fixture_verifies() {
    let report = verify_source("async.ts", ASYNC, Mode::Strict).expect("async fixture");
    assert_eq!(report.verified_count(), 20, "{}", format_report(&report));
    assert!(!report.has_failures(), "{}", format_report(&report));
    let snapshot = report.functions.iter().find(|f| f.name == "snapshot").expect("snapshot");
    assert!(snapshot.axioms.iter().any(|a| a.contains("assume:")));
    assert!(snapshot.obligations.iter().any(|o| o.name == "assert"));
    let calls = report.functions.iter().find(|f| f.name == "wrappedCalls").expect("wrappedCalls");
    assert_eq!(calls.obligations.iter().filter(|o| o.name == "call-requires").count(), 4);
}

#[test]
fn await_wraps_only_the_selected_conditional_value() {
    let source = "
        // @ensures flag => result == 4
        // @ensures !flag => result == 7
        async function choose(flag: boolean): Promise<number> {
            let x = await (flag ? 1 : 2);
            x = await await (flag ? x + 1 : x + 2);
            let a = [await x];
            a[0] = await (flag ? x + 2 : x + 3);
            await (flag ? await 1 : await 0);
            // @assert x >= 2
            return await (flag ? a[0] : await a[0]);
        }
    ";
    let report = verify_source("async.ts", source, Mode::Strict).unwrap();
    assert_eq!(report.verified_count(), 1, "{}", format_report(&report));
    assert!(report.functions[0].obligations.iter().any(|o| o.name == "assert"));
}

#[test]
fn awaited_boolean_calls_work_in_switch_cases_and_equality() {
    let source = "
        // @ensures result
        async function check(flag: boolean): Promise<boolean> {
            switch (await flag) {
                case await echo(flag):
                    return (await echo(flag)) === (await flag);
                default:
                    return false;
            }
        }
        // @ensures flag <=> result
        async function echo(flag: boolean): boolean { return await flag; }
    ";
    let report = verify_source("async.ts", source, Mode::Strict).unwrap();
    assert_eq!(report.verified_count(), 2, "{}", format_report(&report));
}

#[test]
fn await_preserves_array_and_split_types() {
    let source = r#"
        // @ensures result == 5
        async function size(): Promise<number> {
            let words: string[] = await "abc,de".split(await ",", await 2);
            let nums: number[] = await [await words[0].length];
            return nums[0] + (await "d,e".split(","))[0].length
                + (await (await "d,e".split(","))[1]).length;
        }
    "#;
    let report = verify_source("async.ts", source, Mode::Strict).unwrap();
    assert_eq!(report.verified_count(), 1, "{}", format_report(&report));
}

#[test]
fn async_calls_respect_verification_modes() {
    let source = "
        async function plain(): void { await 0; }
        // @verified
        async function caller(): Promise<void> { await plain(); }
    ";
    let gradual = verify_source("async.ts", source, Mode::Gradual).expect("gradual mode");
    assert_eq!(gradual.functions[0].status, FunctionStatus::Unverified);
    assert_eq!(gradual.functions[1].status, FunctionStatus::Verified);
    assert!(gradual.functions[1].warnings.iter().any(|w| w.contains("unverified function plain")));
    let strict = verify_source("async.ts", source, Mode::Strict).expect("strict mode");
    assert_eq!(strict.failed_count(), 2);
    assert!(strict.functions[1].errors.iter().any(|e| e.contains("unverified function plain")));
    let off = verify_source("async.ts", source, Mode::Off).expect("off mode");
    assert_eq!(off.unverified_count(), 2);
    assert_eq!(off.functions[1].warnings.len(), 0);
}

#[test]
fn awaited_trusted_contract_is_an_axiom() {
    let source = "
        // @trusted
        // @requires x >= 0
        // @ensures result == x + 1
        async function next(x: number): Promise<number> { return await (x + 1); }
        // @total
        // @ensures result == 2
        async function caller(): number { return await next(1); }
    ";
    let report = verify_source("async.ts", source, Mode::Strict).expect("trusted async call");
    assert_eq!(report.functions[0].status, FunctionStatus::Trusted);
    let caller = &report.functions[1];
    assert_eq!(caller.status, FunctionStatus::Verified, "{}", format_report(&report));
    assert!(caller.axioms.iter().any(|a| a.contains("trusted function next")));
    assert!(caller.obligations.iter().any(|o| o.name == "call-requires" && o.proved));
}

#[test]
fn awaited_calls_enforce_total_and_never_panics() {
    let source = "
        // @verified
        async function partial(): number { return 1; }
        // @verified
        // @total
        async function total(): number { return await partial(); }
        // @verified
        // @never_panics
        async function safe(): number { return await partial(); }
    ";
    let report = verify_source("async.ts", source, Mode::Gradual).expect("partial async call");
    assert_eq!(report.failed_count(), 2);
    assert!(report.functions[1].errors.iter().any(|e| e.contains("non-total function partial")));
    assert!(
        report.functions[2].errors.iter().any(|e| e.contains("function partial that may panic"))
    );
}

#[test]
fn failed_async_postcondition_invalidates_awaiting_caller() {
    let source = "
        // @ensures result == 1
        async function broken(): number { return await 0; }
        // @ensures result == 2
        async function caller(): number { return (await broken()) + 1; }
    ";
    let report = verify_source("async.ts", source, Mode::Gradual).expect("broken async call");
    assert!(report.functions[0].obligations.iter().any(|o| o.name == "ensures" && !o.proved));
    assert!(
        report.functions[1].errors.iter().any(|e| e.contains("depends on failed function broken"))
    );
}

#[test]
fn awaited_literal_elements_are_checked_before_a_loop_can_break() {
    for head in ["for", "for await"] {
        let source = format!(
            "
            // @requires x > 0
            async function positive(x: number): number {{ return x; }}
            // @verified
            async function caller(): void {{
                {head} (const n of [1, await positive(0)]) {{ break; }}
            }}
        "
        );
        let report = verify_source("async.ts", &source, Mode::Gradual).expect("awaited element");
        assert!(
            report.functions[1].obligations.iter().any(|o| o.name == "call-requires" && !o.proved),
            "{}",
            format_report(&report)
        );
    }
}

#[test]
fn await_and_for_await_require_an_async_function_even_when_unchecked() {
    for statement in ["await 1;", "await (1);", "for await (const x of [1]) {}"] {
        for source in [
            statement.to_owned(),
            format!("function sync(): void {{ {statement} }}"),
            format!("// @trusted\nfunction sync(): void {{ {statement} }}"),
        ] {
            let error = verify_source("async.ts", &source, Mode::Off).expect_err(&source);
            assert!(error.contains("async function"), "{source}: {error}");
        }
    }
}

#[test]
fn async_bindings_cannot_be_named_await() {
    let source = "// @trusted\nasync function f(await: number): number { return 1; }";
    let error = lower_source("async.ts", source).expect_err("invalid async parameter");
    assert!(error.contains("await"), "{error}");
}

#[test]
fn async_calls_must_be_directly_awaited_even_in_unchecked_bodies() {
    for body in [
        "f();",
        "return f();",
        "let x = f();",
        "await +f();",
        "await (f() + 1);",
        "await (true ? f() : 1);",
        "await [f()];",
        "await Math.abs(f());",
        "await f(f());",
        "for await (const x of [f()]) {}",
    ] {
        let source = format!(
            "// @trusted\nasync function caller(): number {{ {body} return 0; }}\nasync function f(): number {{ return 1; }}"
        );
        let error = verify_source("async.ts", &source, Mode::Off).expect_err(body);
        assert!(error.contains("call to async function f must be awaited"), "{body}: {error}");
    }
    let source = "async function f(): number { return 1; } function sync(): number { return f(); }";
    let error = verify_source("async.ts", source, Mode::Gradual).expect_err(source);
    assert!(error.contains("call to async function f must be awaited"), "{error}");
}

#[test]
fn vc_rejects_an_unawaited_async_call_in_ir() {
    let source = "
        // @verified
        function f(): number { return 1; }
        // @verified
        async function caller(): number { return await (f() + 1); }
    ";
    let mut program = lower_source("async.ts", source).expect("sync call under addition");
    program.functions[0].is_async = true;
    let report = verify_program(&program, Mode::Strict);
    assert!(
        report.functions[1]
            .errors
            .iter()
            .any(|e| e.contains("call to async function f must be awaited"))
    );
}

#[test]
fn promise_types_are_restricted_to_async_returns() {
    for source in [
        "function f(): Promise<number> { return 1; }",
        "async function f(x: Promise<number>): number { return await x; }",
        "async function f(): void { let x: Promise<boolean> = true; }",
        "async function f(): void { try { throw 0; } catch (e: Promise<number>) {} }",
        "async function f(): Promise<Promise<number>> { return 1; }",
        "async function f(): Promise { return 1; }",
        "async function f(): Promise<number, boolean> { return 1; }",
    ] {
        let error = verify_source("async.ts", source, Mode::Gradual).expect_err(source);
        assert!(error.contains("Promise"), "{source}: {error}");
    }
}

#[test]
fn generators_and_async_string_or_array_returns_are_rejected() {
    for (source, expected) in [
        ("function* f(): void {}", "generator"),
        ("async function* f(): Promise<void> {}", "generator"),
        ("async function f(): string { return 'a'; }", "string"),
        ("async function f(): Promise<string> { return 'a'; }", "string"),
        ("async function f(): number[] { return [1]; }", "array"),
        ("async function f(): Promise<string[]> { return ['a']; }", "array"),
    ] {
        let error = verify_source("async.ts", source, Mode::Gradual).expect_err(source);
        assert!(error.contains(expected), "{source}: {error}");
    }
}

#[test]
fn for_await_rejects_loop_annotations_and_iterable_element_assignment() {
    for annotation in ["@invariant true", "@decreases 1"] {
        let source = format!(
            "async function f(): void {{\n// {annotation}\nfor await (const x of [1]) {{}}\n}}"
        );
        let error = verify_source("async.ts", &source, Mode::Gradual).expect_err(annotation);
        assert!(error.contains("loop annotations"), "{error}");
    }
    for (array, target) in [("[1]", "a[0]"), ("['a']", "a[0]"), ("[1]", "(await a)[await 0]")] {
        let source = format!(
            "async function f(): void {{ let a = {array}; for await (const x of a) {{ {target} = await x; }} }}"
        );
        let error = verify_source("async.ts", &source, Mode::Gradual).expect_err(array);
        assert!(error.contains("assignment to an element of a"), "{error}");
    }
}

#[test]
fn await_does_not_make_an_index_dynamic() {
    let source = "async function f(i: number): number { let a = [1]; return a[await i]; }";
    let error = lower_source("async.ts", source).expect_err("index must stay literal");
    assert!(error.contains("array index must be a numeric literal"), "{error}");
}

#[test]
fn strict_mode_rejects_unannotated_functions() {
    let gradual = verify_source("strict.ts", STRICT, Mode::Gradual).expect("strict fixture");
    assert!(!gradual.has_failures());
    let unannotated = gradual
        .functions
        .iter()
        .find(|function| function.name == "unannotated")
        .expect("unannotated function");
    assert_eq!(unannotated.status, FunctionStatus::Unverified);
    let strict = verify_source("strict.ts", STRICT, Mode::Strict).expect("strict fixture");
    assert!(strict.has_failures());
    let unannotated = strict
        .functions
        .iter()
        .find(|function| function.name == "unannotated")
        .expect("unannotated function");
    assert_eq!(unannotated.status, FunctionStatus::Failed);
    let verified = strict
        .functions
        .iter()
        .find(|function| function.name == "verified")
        .expect("verified function");
    assert_eq!(verified.status, FunctionStatus::Verified);
}

#[test]
fn trusted_contract_is_an_axiom() {
    let report = verify_source("trusted.ts", TRUSTED, Mode::Gradual).expect("trusted fixture");
    assert!(!report.has_failures(), "{}", format_report(&report));
    let trusted = report
        .functions
        .iter()
        .find(|function| function.name == "trustedAdd")
        .expect("trusted function");
    assert_eq!(trusted.status, FunctionStatus::Trusted);
    assert!(trusted.axioms.iter().any(|axiom| axiom.contains("trusted trustedAdd")));
    let caller = report
        .functions
        .iter()
        .find(|function| function.name == "useTrusted")
        .expect("caller function");
    assert_eq!(caller.status, FunctionStatus::Verified);
    assert!(caller.obligations.iter().any(|obligation| obligation.name == "call-requires"));
    assert!(caller.axioms.iter().any(|axiom| axiom.contains("trusted function trustedAdd")));
}

#[test]
fn bad_contract_fails() {
    let report = verify_source("bad.ts", BAD, Mode::Gradual).expect("bad fixture");
    assert!(report.has_failures());
    let bad =
        report.functions.iter().find(|function| function.name == "bad").expect("bad function");
    assert_eq!(bad.status, FunctionStatus::Failed);
    assert!(bad.obligations.iter().any(|obligation| !obligation.proved));
}

#[test]
fn unsupported_construct_is_reported() {
    let error = verify_source("unsupported.ts", UNSUPPORTED, Mode::Gradual)
        .expect_err("for loop should be rejected");
    assert!(
        error.contains(
            "for-of iterable must be an array literal, array variable or string variable"
        ),
        "{error}"
    );
}

#[test]
fn report_format_mentions_functions() {
    let report = verify_source("basic.ts", BASIC, Mode::Gradual).expect("basic fixture");
    let text = format_report(&report);
    assert!(text.contains("proof mode: Gradual"));
    assert!(text.contains("abs: Verified"));
    assert!(text.contains("core sign: verified=true"));
}

#[test]
fn off_mode_does_not_verify() {
    let report = verify_source("basic.ts", BASIC, Mode::Off).expect("basic fixture");
    assert!(!report.has_failures());
    assert_eq!(report.verified_count(), 0);
    assert_eq!(report.unverified_count(), 547);
}

#[test]
fn bom_and_export_function_are_supported() {
    let source =
        "\u{FEFF}// @verified\nexport function exported(x: number): number { return x; }\n";
    let report =
        verify_source("export.ts", source, Mode::Gradual).expect("export function should lower");
    assert!(!report.has_failures());
    assert_eq!(report.verified_count(), 1);
    assert!(report.core.iter().any(|core| core.function == "exported" && core.verified));
}

#[test]
fn break_outside_loop_is_reported() {
    let source = "// @verified\nfunction f(x: number): number { break; return x; }\n";
    let report = verify_source("break.ts", source, Mode::Gradual).expect("source should lower");
    assert!(report.has_failures());
    let function =
        report.functions.iter().find(|function| function.name == "f").expect("f function");
    assert!(function.errors.iter().any(|error| error.contains("break/continue outside a loop")));
}

#[test]
fn switch_break_in_middle_is_rejected() {
    let source = "// @verified\nfunction f(x: number): number { switch (x) { case 0: break; x = 1; case 1: return 1; } }\n";
    let error = verify_source("switch.ts", source, Mode::Gradual)
        .expect_err("break in the middle of a switch case should be rejected");
    assert!(error.contains("break in the middle of a switch case"), "{error}");
}

#[test]
fn switch_multiple_defaults_are_rejected() {
    let source = "// @verified\nfunction f(x: number): number { switch (x) { default: return 0; default: return 1; } }\n";
    let error = verify_source("switch.ts", source, Mode::Gradual)
        .expect_err("multiple defaults should be rejected");
    assert!(error.contains("multiple default clauses"), "{error}");
}

#[test]
fn conditional_initializer_without_type_is_rejected() {
    let source = "// @verified\nfunction f(x: number, a: number, b: number): number { let y = x > 0 ? a : b; return y; }\n";
    let error = verify_source("cond.ts", source, Mode::Gradual)
        .expect_err("conditional initializer without type should be rejected");
    assert!(error.contains("needs a type annotation or branches with known types"), "{error}");
}

#[test]
fn nested_conditional_expression_is_rejected() {
    let source =
        "// @verified\nfunction f(x: number): number { let y = (x > 0 ? 1 : 0) + 1; return y; }\n";
    let error = verify_source("cond.ts", source, Mode::Gradual)
        .expect_err("nested conditional should be rejected");
    assert!(
        error.contains("conditional expressions are only supported at the top level"),
        "{error}"
    );
}

#[test]
fn throw_new_type_error_is_rejected() {
    let source = "// @verified\nfunction f(x: number): number { throw new TypeError(\"x\"); }\n";
    let error = verify_source("throw.ts", source, Mode::Gradual)
        .expect_err("new TypeError should be rejected");
    assert!(error.contains("only new Error(...) is supported"), "{error}");
}

#[test]
fn throw_new_error_with_non_string_argument_is_rejected() {
    let source = "// @verified\nfunction f(x: number): number { throw new Error(1); }\n";
    let error = verify_source("throw.ts", source, Mode::Gradual)
        .expect_err("new Error with a non-string argument should be rejected");
    assert!(error.contains("new Error argument must be a string expression"), "{error}");
}

#[test]
fn try_without_catch_is_rejected() {
    let source = "// @verified\nfunction f(x: number): number { try { return x; } }\n";
    let error = verify_source("try.ts", source, Mode::Gradual)
        .expect_err("try without catch should be rejected");
    assert!(error.contains("try without catch or finally is not supported"), "{error}");
}

#[test]
fn catch_parameter_shadowing_is_rejected() {
    let source = "// @verified\nfunction f(x: number): number { let e = 0; try { throw x; } catch (e) { return e; } }\n";
    let report = verify_source("try.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("catch parameter e shadows an existing variable")),
        "{:?}",
        function.errors
    );
}

#[test]
fn catch_parameter_for_error_is_unbound() {
    let source = "// @verified\nfunction f(x: number): number { try { throw new Error(\"x\"); } catch (e) { return e; } }\n";
    let report = verify_source("try.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("unbound variable e")),
        "{:?}",
        function.errors
    );
}

#[test]
fn math_pow_is_rejected() {
    let source = "// @verified\nfunction f(x: number): number { return Math.pow(x, 2); }\n";
    let error =
        verify_source("math.ts", source, Mode::Gradual).expect_err("Math.pow should be rejected");
    assert!(error.contains("unsupported Math method pow"), "{error}");
}

#[test]
fn math_abs_arity_is_checked() {
    let source = "// @verified\nfunction f(x: number): number { return Math.abs(); }\n";
    let report = verify_source("math.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("Math.abs expects 1 argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn math_min_arity_is_checked() {
    let source = "// @verified\nfunction f(x: number): number { return Math.min(x); }\n";
    let report = verify_source("math.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("Math.min expects 2 arguments")),
        "{:?}",
        function.errors
    );
}

#[test]
fn math_abs_type_is_checked() {
    let source = "// @verified\nfunction f(flag: boolean): number { return Math.abs(flag); }\n";
    let report = verify_source("math.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("Math.abs expects a number")),
        "{:?}",
        function.errors
    );
}

#[test]
fn math_min_type_is_checked() {
    let source = "// @verified\nfunction f(x: number, flag: boolean): number { return Math.min(x, flag); }\n";
    let report = verify_source("math.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("Math.min expects numbers")),
        "{:?}",
        function.errors
    );
}

#[test]
fn math_floor_arity_is_checked() {
    let source = "// @verified\nfunction f(x: number): number { return Math.floor(); }\n";
    let report = verify_source("math.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("Math.floor expects 1 argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn math_floor_type_is_checked() {
    let source = "// @verified\nfunction f(flag: boolean): number { return Math.floor(flag); }\n";
    let report = verify_source("math.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("Math.floor expects a number")),
        "{:?}",
        function.errors
    );
}

#[test]
fn math_trunc_type_is_checked() {
    let source = "// @verified\nfunction f(flag: boolean): number { return Math.trunc(flag); }\n";
    let report = verify_source("math.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("Math.trunc expects a number")),
        "{:?}",
        function.errors
    );
}

#[test]
fn math_sqrt_arity_is_checked() {
    let source = "// @verified\nfunction f(x: number): number { return Math.sqrt(); }\n";
    let report = verify_source("math.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("Math.sqrt expects 1 argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn math_sqrt_type_is_checked() {
    let source = "// @verified\nfunction f(flag: boolean): number { return Math.sqrt(flag); }\n";
    let report = verify_source("math.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("Math.sqrt expects a number")),
        "{:?}",
        function.errors
    );
}

#[test]
fn math_sin_type_is_checked() {
    let source = "// @verified\nfunction f(flag: boolean): number { return Math.sin(flag); }\n";
    let report = verify_source("math.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("Math.sin expects a number")),
        "{:?}",
        function.errors
    );
}

#[test]
fn math_log_arity_is_checked() {
    let source = "// @verified\nfunction f(x: number): number { return Math.log(); }\n";
    let report = verify_source("math.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("Math.log expects 1 argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn math_log_type_is_checked() {
    let source = "// @verified\nfunction f(flag: boolean): number { return Math.log(flag); }\n";
    let report = verify_source("math.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("Math.log expects a number")),
        "{:?}",
        function.errors
    );
}

#[test]
fn math_log2_type_is_checked() {
    let source = "// @verified\nfunction f(flag: boolean): number { return Math.log2(flag); }\n";
    let report = verify_source("math.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("Math.log2 expects a number")),
        "{:?}",
        function.errors
    );
}

#[test]
fn array_out_of_bounds_is_reported() {
    let source = "// @verified\nfunction f(): number { let a: number[] = [1, 2]; return a[2]; }\n";
    let report = verify_source("array.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("array index 2 out of bounds for a (length 2)")),
        "{:?}",
        function.errors
    );
}

#[test]
fn array_non_constant_index_is_rejected() {
    let source = "// @verified\nfunction f(): number { let a: number[] = [1, 2]; let i = 0; return a[i]; }\n";
    let error = verify_source("array.ts", source, Mode::Gradual)
        .expect_err("non-constant array index should be rejected");
    assert!(error.contains("array index must be a numeric literal"), "{error}");
}

#[test]
fn array_copy_is_rejected() {
    let source = "// @verified\nfunction f(): number { let a: number[] = [1, 2]; let b: number[] = a; return b[0]; }\n";
    let error = verify_source("array.ts", source, Mode::Gradual)
        .expect_err("array copy should be rejected");
    assert!(error.contains("array initializer for b must be an array literal"), "{error}");
}

#[test]
fn array_length_assignment_is_rejected() {
    let source = "// @verified\nfunction f(): number { let a: number[] = [1, 2]; a.length = 0; return a.length; }\n";
    let error = verify_source("array.ts", source, Mode::Gradual)
        .expect_err("assignment to .length should be rejected");
    assert!(error.contains("assignment target must be an identifier or array element"), "{error}");
}

#[test]
fn array_mixed_elements_are_rejected() {
    let source =
        "// @verified\nfunction f(): number { let a: number[] = [1, true]; return a[0]; }\n";
    let error = verify_source("array.ts", source, Mode::Gradual)
        .expect_err("mixed array elements should be rejected");
    assert!(error.contains("array elements must be numbers"), "{error}");
}

#[test]
fn array_type_mismatch_is_rejected() {
    let source = "// @verified\nfunction f(): number { let a: number[] = 1; return a[0]; }\n";
    let error = verify_source("array.ts", source, Mode::Gradual)
        .expect_err("non-array initializer should be rejected");
    assert!(error.contains("array initializer for a must be an array literal"), "{error}");
}

#[test]
fn array_parameter_is_rejected() {
    let source = "// @verified\nfunction f(a: number[]): number { return a[0]; }\n";
    let error = verify_source("array.ts", source, Mode::Gradual)
        .expect_err("array parameter should be rejected");
    assert!(error.contains("array parameters are not supported in f"), "{error}");
}

#[test]
fn array_return_is_rejected() {
    let source = "// @verified\nfunction f(): number[] { return [1, 2]; }\n";
    let error = verify_source("array.ts", source, Mode::Gradual)
        .expect_err("array return type should be rejected");
    assert!(error.contains("array return types are not supported in f"), "{error}");
}

#[test]
fn array_string_type_is_rejected() {
    let source = "// @verified\nfunction f(): number { let a: string[] = [1]; return a[0]; }\n";
    let report = verify_source("array.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error
                .contains("type mismatch for a: expected StringArray, got NumberArray")),
        "{:?}",
        function.errors
    );
}

#[test]
fn array_nested_literal_is_rejected() {
    let source = "// @verified\nfunction f(): number { let a: number[] = [[1]]; return a[0]; }\n";
    let error = verify_source("array.ts", source, Mode::Gradual)
        .expect_err("nested array literal should be rejected");
    assert!(error.contains("array elements must be numbers"), "{error}");
}

#[test]
fn array_element_assignment_type_is_checked() {
    let source = "// @verified\nfunction f(): number { let a: number[] = [1, 2]; a[0] = true; return a[0]; }\n";
    let report = verify_source("array.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("array element assignment to a requires a number")),
        "{:?}",
        function.errors
    );
}

#[test]
fn array_element_assignment_out_of_bounds_is_reported() {
    let source =
        "// @verified\nfunction f(): number { let a: number[] = [1, 2]; a[2] = 3; return a[0]; }\n";
    let report = verify_source("array.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("array index 2 out of bounds for a (length 2)")),
        "{:?}",
        function.errors
    );
}

#[test]
fn array_element_assignment_to_non_array_is_reported() {
    let source = "// @verified\nfunction f(): number { let x = 1; x[0] = 2; return x; }\n";
    let report = verify_source("array.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("assignment target x is not an array")),
        "{:?}",
        function.errors
    );
}

#[test]
fn array_element_assignment_to_unbound_is_reported() {
    let source = "// @verified\nfunction f(): number { a[0] = 1; return 0; }\n";
    let report = verify_source("array.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("assignment to unbound array a")),
        "{:?}",
        function.errors
    );
}

#[test]
fn array_assignment_in_loop_is_reported() {
    let source = "// @verified\nfunction f(): number { let a: number[] = [1, 2]; let i = 0; while (i < 2) { a[0] = a[0] + 1; i = i + 1; } return a[0]; }\n";
    let report = verify_source("array.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("array variable a assigned in loop is not supported")),
        "{:?}",
        function.errors
    );
}

#[test]
fn array_conditional_initializer_is_rejected() {
    let source = "// @verified\nfunction f(flag: boolean): number { let a: number[] = flag ? [1] : [2]; return a[0]; }\n";
    let error = verify_source("array.ts", source, Mode::Gradual)
        .expect_err("conditional array initializer should be rejected");
    assert!(error.contains("conditional initializer for a cannot have array type"), "{error}");
}

#[test]
fn math_atan_arity_is_checked() {
    let source = "// @verified\nfunction f(x: number): number { return Math.atan(); }\n";
    let report = verify_source("math.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("Math.atan expects 1 argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn math_atan_type_is_checked() {
    let source = "// @verified\nfunction f(flag: boolean): number { return Math.atan(flag); }\n";
    let report = verify_source("math.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("Math.atan expects a number")),
        "{:?}",
        function.errors
    );
}

#[test]
fn math_atan2_arity_is_checked() {
    let source = "// @verified\nfunction f(x: number): number { return Math.atan2(x); }\n";
    let report = verify_source("math.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("Math.atan2 expects 2 arguments")),
        "{:?}",
        function.errors
    );
}

#[test]
fn math_hypot_type_is_checked() {
    let source = "// @verified\nfunction f(x: number, flag: boolean): number { return Math.hypot(x, flag); }\n";
    let report = verify_source("math.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("Math.hypot expects numbers")),
        "{:?}",
        function.errors
    );
}

#[test]
fn math_sqrt5_constant_is_rejected() {
    let source = "// @verified\nfunction f(): number { return Math.SQRT5; }\n";
    let error =
        verify_source("math.ts", source, Mode::Gradual).expect_err("Math.SQRT5 should be rejected");
    assert!(
        error.contains("only Math constants and array .length property access are supported"),
        "{error}"
    );
}

#[test]
fn math_pi_call_is_rejected() {
    let source = "// @verified\nfunction f(): number { return Math.PI(); }\n";
    let error =
        verify_source("math.ts", source, Mode::Gradual).expect_err("Math.PI() should be rejected");
    assert!(error.contains("unsupported Math method PI"), "{error}");
}

#[test]
fn math_e_assignment_is_rejected() {
    let source = "// @verified\nfunction f(): number { Math.E = 1; return Math.E; }\n";
    let error = verify_source("math.ts", source, Mode::Gradual)
        .expect_err("assignment to Math.E should be rejected");
    assert!(error.contains("assignment target must be an identifier or array element"), "{error}");
}

#[test]
fn math_sqrt3_constant_is_rejected() {
    let source = "// @verified\nfunction f(): number { return Math.SQRT3; }\n";
    let error =
        verify_source("math.ts", source, Mode::Gradual).expect_err("Math.SQRT3 should be rejected");
    assert!(
        error.contains("only Math constants and array .length property access are supported"),
        "{error}"
    );
}

#[test]
fn math_ln2_call_is_rejected() {
    let source = "// @verified\nfunction f(): number { return Math.LN2(); }\n";
    let error =
        verify_source("math.ts", source, Mode::Gradual).expect_err("Math.LN2() should be rejected");
    assert!(error.contains("unsupported Math method LN2"), "{error}");
}

#[test]
fn for_of_over_array_variable_verifies() {
    let source = "// @verified\nfunction f(): number { let a: number[] = [1, 2]; let sum = 0; for (const x of a) { sum = sum + x; } return sum; }\n";
    let report = verify_source("forof.ts", source, Mode::Gradual)
        .expect("for-of over an array variable should lower");
    assert!(!report.has_failures(), "{:?}", report.functions[0].errors);
    assert_eq!(report.functions[0].status, FunctionStatus::Verified);
}

#[test]
fn for_of_over_non_array_is_rejected() {
    let source = "// @verified\nfunction f(): number { let sum = 0; for (const x of 1) { sum = sum + x; } return sum; }\n";
    let error = verify_source("forof.ts", source, Mode::Gradual)
        .expect_err("for-of over a non-array should be rejected");
    assert!(
        error.contains(
            "for-of iterable must be an array literal, array variable or string variable"
        ),
        "{error}"
    );
}

#[test]
fn for_of_destructuring_is_rejected() {
    let source = "// @verified\nfunction f(): number { let sum = 0; for (const [x] of [[1]]) { sum = sum + x; } return sum; }\n";
    let error = verify_source("forof.ts", source, Mode::Gradual)
        .expect_err("for-of destructuring should be rejected");
    assert!(error.contains("for-of loop variable must be an identifier"), "{error}");
}

#[test]
fn for_of_boolean_variable_is_rejected() {
    let source = "// @verified\nfunction f(): number { let sum = 0; for (const x: boolean of [1, 2]) { sum = sum + x; } return sum; }\n";
    let error = verify_source("forof.ts", source, Mode::Gradual)
        .expect_err("for-of boolean variable should be rejected");
    assert!(error.contains("for-of loop variable must be a number"), "{error}");
}

#[test]
fn for_of_mixed_elements_are_rejected() {
    let source = "// @verified\nfunction f(): number { let sum = 0; for (const x of [1, true]) { sum = sum + x; } return sum; }\n";
    let error = verify_source("forof.ts", source, Mode::Gradual)
        .expect_err("for-of mixed elements should be rejected");
    assert!(error.contains("for-of array elements must be numbers"), "{error}");
}

#[test]
fn for_of_loop_annotations_are_rejected() {
    let source = "// @verified\nfunction f(): number {\n  let sum = 0;\n  // @invariant sum >= 0\n  for (const x of [1, 2]) { sum = sum + x; }\n  return sum;\n}\n";
    let error = verify_source("forof.ts", source, Mode::Gradual)
        .expect_err("loop annotations on for-of should be rejected");
    assert!(error.contains("loop annotations on for-of are not supported"), "{error}");
}

#[test]
fn for_of_shadowing_is_reported() {
    let source = "// @verified\nfunction f(): number { let x = 1; let sum = 0; for (const x of [1, 2]) { sum = sum + x; } return sum; }\n";
    let report = verify_source("forof.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("shadowing variable x is not supported")),
        "{:?}",
        function.errors
    );
}

#[test]
fn for_of_without_declaration_is_rejected() {
    let source = "// @verified\nfunction f(): number { let x = 0; let sum = 0; for (x of [1, 2]) { sum = sum + x; } return sum; }\n";
    let error = verify_source("forof.ts", source, Mode::Gradual)
        .expect_err("for-of without a declaration should be rejected");
    assert!(error.contains("for-of initializer must be a variable declaration"), "{error}");
}

#[test]
fn for_await_of_array_literal_verifies() {
    let source = "// @ensures result == 3\nasync function f(): number { let sum = 0; for await (const x of [1, 2]) { sum = sum + x; } return sum; }\n";
    let report = verify_source("forof.ts", source, Mode::Gradual).expect("array literal");
    assert_eq!(report.verified_count(), 1, "{}", format_report(&report));
}

#[test]
fn string_parameter_is_rejected() {
    let source = "// @verified\nfunction f(s: string): number { return s.length; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("string parameter should be rejected");
    assert!(error.contains("string parameters are not supported in f"), "{error}");
}

#[test]
fn string_return_is_rejected() {
    let source = "// @verified\nfunction f(): string { return \"abc\"; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("string return should be rejected");
    assert!(error.contains("string return types are not supported in f"), "{error}");
}

#[test]
fn string_type_mismatch_is_reported() {
    let source = "// @verified\nfunction f(): number { let s: string = 1; return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("type mismatch for s: expected String, got Number")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_loop_assignment_is_reported() {
    let source = "// @verified\nfunction f(flag: boolean): number { let s = \"abc\"; while (flag) { s = \"def\"; } return s.length; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string variable s assigned in loop is not supported")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_length_assignment_is_rejected() {
    let source =
        "// @verified\nfunction f(): number { let s = \"abc\"; s.length = 0; return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("string length assignment should be rejected");
    assert!(error.contains("assignment target must be an identifier or array element"), "{error}");
}

#[test]
fn string_index_return_type_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; return s[0]; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("return type mismatch: expected Number, got String")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_concat_number_is_rejected() {
    let source = "// @verified\nfunction f(): number { let s = \"a\" + 1; return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("string plus number should be rejected");
    assert!(error.contains("unsupported numeric expression StringLiteral"), "{error}");
}

#[test]
fn string_index_out_of_bounds_is_reported() {
    let source =
        "// @verified\nfunction f(): number { let s = \"abc\"; let c: string = s[3]; return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string index 3 out of bounds for s (length 3)")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_index_non_ascii_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"đź€\"; let c: string = s[0]; return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string indexing is only supported for ASCII strings (s)")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_index_number_type_is_reported() {
    let source =
        "// @verified\nfunction f(): number { let s = \"abc\"; let c: number = s[0]; return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("type mismatch for c: expected Number, got String")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_literal_index_is_rejected() {
    let source = "// @verified\nfunction f(): number { let c = \"abc\"[1]; return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("string literal indexing should be rejected");
    assert!(error.contains("index access target must be an identifier"), "{error}");
}

#[test]
fn string_method_unknown_is_rejected() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; return s.foo(); }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("unknown string method should be rejected");
    assert!(error.contains("unsupported method foo on s"), "{error}");
}

#[test]
fn string_method_arity_is_checked() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; if (s.startsWith()) { return 1; } return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method startsWith expects 1 to 2 arguments")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_type_is_checked() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; if (s.startsWith(1)) { return 1; } return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method startsWith expects a string argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_constant_index_is_checked() {
    let source = "// @verified\nfunction f(i: number): number { let s = \"abc\"; let c: string = s.charAt(i); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method charAt expects a constant numeric argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_non_ascii_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"đź€\"; let c: string = s.charAt(0); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error
                .contains("string method charAt is only supported for ASCII strings (s)")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_char_code_at_out_of_bounds_is_reported() {
    let source =
        "// @verified\nfunction f(): number { let s = \"abc\"; return s.charCodeAt(3); }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method charCodeAt index out of bounds")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_repeat_negative_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let t: string = s.repeat(-1); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method repeat expects a non-negative count")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_repeat_too_large_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let t: string = s.repeat(1001); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method repeat count is too large")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_pad_start_too_large_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let t: string = s.padStart(10001, \"0\"); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method padStart target length is too large")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_on_number_is_reported() {
    let source = "// @verified\nfunction f(): number { let x = 1; let b = x.startsWith(\"a\"); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("call to unknown function x.startsWith")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_length_on_boolean_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; return s.startsWith(\"a\").length; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method startsWith does not return a string")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_length_on_number_is_reported() {
    let source =
        "// @verified\nfunction f(): number { let s = \"abc\"; return s.indexOf(\"b\").length; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method indexOf does not return a string")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_length_on_char_code_is_reported() {
    let source =
        "// @verified\nfunction f(): number { let s = \"abc\"; return s.charCodeAt(0).length; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method charCodeAt does not return a string")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_length_on_locale_compare_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; return s.localeCompare(\"abc\").length; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method localeCompare does not return a string")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_length_on_array_element_is_reported() {
    let source =
        "// @verified\nfunction f(): number { let a: number[] = [1, 2]; return a[0].length; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("unbound string variable a")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_length_on_number_literal_is_rejected() {
    let source = "// @verified\nfunction f(): number { return (1).length; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("number literal length should be rejected");
    assert!(
        error.contains("only Math constants and array .length property access are supported"),
        "{error}"
    );
}

#[test]
fn string_method_length_on_math_call_is_rejected() {
    let source = "// @verified\nfunction f(): number { return Math.abs(-1).length; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("Math call length should be rejected");
    assert!(
        error.contains("only Math constants and array .length property access are supported"),
        "{error}"
    );
}

#[test]
fn string_method_length_on_user_call_is_rejected() {
    let source = "// @verified\nfunction g(): number { return 1; }\n// @verified\nfunction f(): number { return g().length; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("user call length should be rejected");
    assert!(
        error.contains("only Math constants and array .length property access are supported"),
        "{error}"
    );
}

#[test]
fn string_method_length_on_conditional_is_rejected() {
    let source = "// @verified\nfunction f(flag: boolean): number { return (flag ? \"a\" : \"b\").length; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("conditional length should be rejected");
    assert!(
        error.contains("only Math constants and array .length property access are supported"),
        "{error}"
    );
}

#[test]
fn string_method_length_on_array_literal_is_rejected() {
    let source = "// @verified\nfunction f(): number { return [1, 2].length; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("array literal length should be rejected");
    assert!(
        error.contains("only Math constants and array .length property access are supported"),
        "{error}"
    );
}

#[test]
fn throw_new_error_number_is_rejected() {
    let source = "// @verified\nfunction f(): number { throw new Error(1); }\n";
    let error = verify_source("error.ts", source, Mode::Gradual)
        .expect_err("new Error(number) should be rejected");
    assert!(error.contains("new Error argument must be a string expression"), "{error}");
}

#[test]
fn throw_new_error_boolean_is_rejected() {
    let source = "// @verified\nfunction f(): number { throw new Error(true); }\n";
    let error = verify_source("error.ts", source, Mode::Gradual)
        .expect_err("new Error(boolean) should be rejected");
    assert!(error.contains("new Error argument must be a string expression"), "{error}");
}

#[test]
fn throw_new_error_array_is_rejected() {
    let source = "// @verified\nfunction f(): number { throw new Error([1]); }\n";
    let error = verify_source("error.ts", source, Mode::Gradual)
        .expect_err("new Error(array) should be rejected");
    assert!(error.contains("new Error argument must be a string expression"), "{error}");
}

#[test]
fn throw_new_error_math_call_is_rejected() {
    let source = "// @verified\nfunction f(): number { throw new Error(Math.abs(-1)); }\n";
    let error = verify_source("error.ts", source, Mode::Gradual)
        .expect_err("new Error(Math call) should be rejected");
    assert!(error.contains("new Error argument must be a string expression"), "{error}");
}

#[test]
fn throw_new_error_user_call_is_rejected() {
    let source = "// @verified\nfunction g(): number { return 1; }\n// @verified\nfunction f(): number { throw new Error(g()); }\n";
    let error = verify_source("error.ts", source, Mode::Gradual)
        .expect_err("new Error(user call) should be rejected");
    assert!(error.contains("new Error argument must be a string expression"), "{error}");
}

#[test]
fn throw_new_error_conditional_is_rejected() {
    let source = "// @verified\nfunction f(flag: boolean): number { throw new Error(flag ? \"a\" : \"b\"); }\n";
    let error = verify_source("error.ts", source, Mode::Gradual)
        .expect_err("new Error(conditional) should be rejected");
    assert!(error.contains("new Error argument must be a string expression"), "{error}");
}

#[test]
fn throw_new_error_two_args_is_rejected() {
    let source = "// @verified\nfunction f(): number { throw new Error(\"a\", \"b\"); }\n";
    let error = verify_source("error.ts", source, Mode::Gradual)
        .expect_err("new Error with two arguments should be rejected");
    assert!(error.contains("new Error takes at most one string argument"), "{error}");
}

#[test]
fn throw_new_error_boolean_method_is_rejected() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; throw new Error(s.startsWith(\"a\")); }\n";
    let error = verify_source("error.ts", source, Mode::Gradual)
        .expect_err("new Error(boolean method) should be rejected");
    assert!(error.contains("new Error argument must be a string expression"), "{error}");
}

#[test]
fn throw_new_error_number_method_is_rejected() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; throw new Error(s.indexOf(\"b\")); }\n";
    let error = verify_source("error.ts", source, Mode::Gradual)
        .expect_err("new Error(number method) should be rejected");
    assert!(error.contains("new Error argument must be a string expression"), "{error}");
}

#[test]
fn throw_new_error_length_is_rejected() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; throw new Error(s.charAt(0).length); }\n";
    let error = verify_source("error.ts", source, Mode::Gradual)
        .expect_err("new Error(length) should be rejected");
    assert!(error.contains("new Error argument must be a string expression"), "{error}");
}

#[test]
fn throw_new_error_string_method_length_is_rejected() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; throw new Error(s.toUpperCase().length); }\n";
    let error = verify_source("error.ts", source, Mode::Gradual)
        .expect_err("new Error(string method length) should be rejected");
    assert!(error.contains("new Error argument must be a string expression"), "{error}");
}

#[test]
fn throw_new_error_string_literal_length_is_rejected() {
    let source = "// @verified\nfunction f(): number { throw new Error(\"abc\".length); }\n";
    let error = verify_source("error.ts", source, Mode::Gradual)
        .expect_err("new Error(string literal length) should be rejected");
    assert!(error.contains("new Error argument must be a string expression"), "{error}");
}

#[test]
fn throw_new_error_string_index_length_is_rejected() {
    let source =
        "// @verified\nfunction f(): number { let s = \"abc\"; throw new Error(s[0].length); }\n";
    let error = verify_source("error.ts", source, Mode::Gradual)
        .expect_err("new Error(string index length) should be rejected");
    assert!(error.contains("new Error argument must be a string expression"), "{error}");
}

#[test]
fn throw_new_error_string_concat_length_is_rejected() {
    let source =
        "// @verified\nfunction f(): number { throw new Error((\"a\" + \"b\").length); }\n";
    let error = verify_source("error.ts", source, Mode::Gradual)
        .expect_err("new Error(string concat length) should be rejected");
    assert!(error.contains("new Error argument must be a string expression"), "{error}");
}

#[test]
fn nested_string_method_unknown_is_rejected() {
    let source =
        "// @verified\nfunction f(): number { let s = \"abc\"; return s.charAt(0).foo(); }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("unknown nested string method should be rejected");
    assert!(
        error.contains(
            "only direct function calls, Math.* and supported string methods are supported"
        ),
        "{error}"
    );
}

#[test]
fn nested_string_method_on_number_is_reported() {
    let source =
        "// @verified\nfunction f(): number { let x = 1; return x.toUpperCase().charAt(0); }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("unbound string variable x")),
        "{:?}",
        function.errors
    );
}

#[test]
fn nested_string_method_length_on_boolean_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; return s.charAt(0).startsWith(\"a\").length; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method startsWith does not return a string")),
        "{:?}",
        function.errors
    );
}

#[test]
fn nested_string_method_length_on_number_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; return s.toUpperCase().charCodeAt(0).length; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method charCodeAt does not return a string")),
        "{:?}",
        function.errors
    );
}

#[test]
fn nested_string_method_on_math_is_rejected() {
    let source = "// @verified\nfunction f(): number { return Math.abs(-1).toUpperCase(); }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("nested string method on Math call should be rejected");
    assert!(
        error.contains(
            "only direct function calls, Math.* and supported string methods are supported"
        ),
        "{error}"
    );
}

#[test]
fn nested_string_method_on_conditional_is_rejected() {
    let source = "// @verified\nfunction f(flag: boolean): number { return (flag ? \"a\" : \"b\").toUpperCase(); }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("nested string method on conditional should be rejected");
    assert!(
        error.contains(
            "only direct function calls, Math.* and supported string methods are supported"
        ),
        "{error}"
    );
}

#[test]
fn nested_string_method_on_array_literal_is_rejected() {
    let source = "// @verified\nfunction f(): number { return [1, 2].toUpperCase(); }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("nested string method on array literal should be rejected");
    assert!(
        error.contains(
            "only direct function calls, Math.* and supported string methods are supported"
        ),
        "{error}"
    );
}

#[test]
fn nested_string_method_on_number_literal_is_rejected() {
    let source = "// @verified\nfunction f(): number { return (1).toUpperCase(); }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("nested string method on number literal should be rejected");
    assert!(
        error.contains(
            "only direct function calls, Math.* and supported string methods are supported"
        ),
        "{error}"
    );
}

#[test]
fn nested_string_method_on_string_literal_return_is_reported() {
    let source = "// @verified\nfunction f(): number { return \"abc\".toUpperCase(); }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("return type mismatch: expected Number, got String")),
        "{:?}",
        function.errors
    );
}

#[test]
fn nested_string_method_boolean_on_number_is_reported() {
    let source = "// @verified\nfunction f(): number { let x = 1; if (x.toUpperCase().startsWith(\"a\")) { return 1; } return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("unbound string variable x")),
        "{:?}",
        function.errors
    );
}

#[test]
fn nested_string_method_number_on_number_is_reported() {
    let source = "// @verified\nfunction f(): number { let x = 1; return x.toUpperCase().indexOf(\"a\"); }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("unbound string variable x")),
        "{:?}",
        function.errors
    );
}

#[test]
fn nested_string_method_boolean_on_math_is_rejected() {
    let source = "// @verified\nfunction f(): number { if (Math.abs(-1).toUpperCase().startsWith(\"a\")) { return 1; } return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("nested boolean string method on Math call should be rejected");
    assert!(
        error.contains(
            "only direct function calls, Math.* and supported string methods are supported"
        ),
        "{error}"
    );
}

#[test]
fn nested_string_method_number_on_conditional_is_rejected() {
    let source = "// @verified\nfunction f(flag: boolean): number { return (flag ? \"a\" : \"b\").toUpperCase().indexOf(\"a\"); }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("nested number string method on conditional should be rejected");
    assert!(
        error.contains(
            "only direct function calls, Math.* and supported string methods are supported"
        ),
        "{error}"
    );
}

#[test]
fn nested_string_method_boolean_on_array_literal_is_rejected() {
    let source = "// @verified\nfunction f(): number { if ([1, 2].toUpperCase().startsWith(\"a\")) { return 1; } return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("nested boolean string method on array literal should be rejected");
    assert!(
        error.contains(
            "only direct function calls, Math.* and supported string methods are supported"
        ),
        "{error}"
    );
}

#[test]
fn nested_string_method_number_on_number_literal_is_rejected() {
    let source =
        "// @verified\nfunction f(): number { return (1).toUpperCase().indexOf(\"a\"); }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("nested number string method on number literal should be rejected");
    assert!(
        error.contains(
            "only direct function calls, Math.* and supported string methods are supported"
        ),
        "{error}"
    );
}

#[test]
fn nested_string_method_boolean_on_string_literal_return_is_reported() {
    let source =
        "// @verified\nfunction f(): number { return \"abc\".toUpperCase().startsWith(\"A\"); }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("return type mismatch: expected Number, got Boolean")),
        "{:?}",
        function.errors
    );
}

#[test]
fn switch_string_case_number_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; switch (s) { case 1: return 1; default: return 0; } }\n";
    let report = verify_source("switch.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("unbound numeric variable")),
        "{:?}",
        function.errors
    );
}

#[test]
fn switch_number_case_string_is_reported() {
    let source = "// @verified\nfunction f(): number { let n = 1; switch (n) { case \"a\": return 1; default: return 0; } }\n";
    let report = verify_source("switch.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("unbound string variable")),
        "{:?}",
        function.errors
    );
}

#[test]
fn switch_string_case_boolean_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; switch (s) { case true: return 1; default: return 0; } }\n";
    let report = verify_source("switch.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("unbound boolean variable")),
        "{:?}",
        function.errors
    );
}

#[test]
fn switch_string_case_conditional_is_rejected() {
    let source = "// @verified\nfunction f(flag: boolean): number { let s = \"abc\"; switch (s) { case flag ? \"a\" : \"b\": return 1; default: return 0; } }\n";
    let error = verify_source("switch.ts", source, Mode::Gradual)
        .expect_err("conditional switch case should be rejected");
    assert!(
        error.contains("conditional expressions are only supported at the top level"),
        "{error}"
    );
}

#[test]
fn switch_string_case_unknown_method_is_rejected() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; switch (s) { case s.foo(): return 1; default: return 0; } }\n";
    let error = verify_source("switch.ts", source, Mode::Gradual)
        .expect_err("unknown method switch case should be rejected");
    assert!(error.contains("unsupported method foo on s"), "{error}");
}

#[test]
fn switch_string_case_math_call_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; switch (s) { case Math.abs(-1): return 1; default: return 0; } }\n";
    let report = verify_source("switch.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("unbound numeric variable")),
        "{:?}",
        function.errors
    );
}

#[test]
fn switch_string_case_user_call_is_reported() {
    let source = "// @verified\nfunction g(): number { return 1; }\n// @verified\nfunction f(): number { let s = \"abc\"; switch (s) { case g(): return 1; default: return 0; } }\n";
    let report = verify_source("switch.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[1];
    assert!(
        function.errors.iter().any(|error| error.contains("unbound numeric variable")),
        "{:?}",
        function.errors
    );
}

#[test]
fn switch_string_case_string_literal_length_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; switch (s) { case \"abc\".length: return 1; default: return 0; } }\n";
    let report = verify_source("switch.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("unbound numeric variable")),
        "{:?}",
        function.errors
    );
}

#[test]
fn switch_string_case_string_method_length_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; switch (s) { case s.toUpperCase().length: return 1; default: return 0; } }\n";
    let report = verify_source("switch.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("unbound numeric variable")),
        "{:?}",
        function.errors
    );
}

#[test]
fn switch_string_case_string_method_boolean_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; switch (s) { case s.startsWith(\"a\"): return 1; default: return 0; } }\n";
    let report = verify_source("switch.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("unbound boolean variable")),
        "{:?}",
        function.errors
    );
}

#[test]
fn switch_string_case_string_method_number_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; switch (s) { case s.indexOf(\"a\"): return 1; default: return 0; } }\n";
    let report = verify_source("switch.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("unbound numeric variable")),
        "{:?}",
        function.errors
    );
}

#[test]
fn switch_string_case_variable_number_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let n = 1; switch (s) { case n: return 1; default: return 0; } }\n";
    let report = verify_source("switch.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("unbound numeric variable")),
        "{:?}",
        function.errors
    );
}

#[test]
fn switch_number_case_variable_string_is_reported() {
    let source = "// @verified\nfunction f(): number { let n = 1; let s = \"abc\"; switch (n) { case s: return 1; default: return 0; } }\n";
    let report = verify_source("switch.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("unbound string variable")),
        "{:?}",
        function.errors
    );
}

#[test]
fn switch_string_case_index_number_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let a: number[] = [1, 2]; switch (s) { case a[0]: return 1; default: return 0; } }\n";
    let report = verify_source("switch.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("unbound numeric variable")),
        "{:?}",
        function.errors
    );
}

#[test]
fn switch_number_case_index_string_is_reported() {
    let source = "// @verified\nfunction f(): number { let n = 1; let s = \"abc\"; switch (n) { case s[0]: return 1; default: return 0; } }\n";
    let report = verify_source("switch.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("unbound string variable")),
        "{:?}",
        function.errors
    );
}

#[test]
fn switch_string_case_boolean_variable_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let b = true; switch (s) { case b: return 1; default: return 0; } }\n";
    let report = verify_source("switch.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("unbound numeric variable")),
        "{:?}",
        function.errors
    );
}

#[test]
fn switch_conditional_expression_is_rejected() {
    let source = "// @verified\nfunction f(flag: boolean): number { switch (flag ? \"a\" : \"b\") { case \"a\": return 1; default: return 0; } }\n";
    let error = verify_source("switch.ts", source, Mode::Gradual)
        .expect_err("conditional switch expression should be rejected");
    assert!(
        error.contains("conditional expressions are only supported at the top level"),
        "{error}"
    );
}

#[test]
fn string_variable_equality_number_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let n = 1; if (s == n) { return 1; } return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("unbound string variable n")),
        "{:?}",
        function.errors
    );
}

#[test]
fn number_variable_equality_string_is_reported() {
    let source = "// @verified\nfunction f(): number { let n = 1; let s = \"abc\"; if (n == s) { return 1; } return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("unbound string variable n")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_variable_concat_number_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let n = 1; let u: string = s + n; return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("unbound string variable n")),
        "{:?}",
        function.errors
    );
}

#[test]
fn number_variable_concat_string_is_reported() {
    let source = "// @verified\nfunction f(): number { let n = 1; let s = \"abc\"; let u: string = n + s; return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("unbound string variable n")),
        "{:?}",
        function.errors
    );
}

#[test]
fn boolean_variable_equality_number_is_reported() {
    let source = "// @verified\nfunction f(): number { let b = true; let n = 1; if (b == n) { return 1; } return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("unbound numeric variable b")),
        "{:?}",
        function.errors
    );
}

#[test]
fn boolean_variable_equality_string_is_reported() {
    let source = "// @verified\nfunction f(): number { let b = true; let s = \"abc\"; if (b == s) { return 1; } return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("unbound string variable b")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_variable_equality_boolean_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let b = true; if (s == b) { return 1; } return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("unbound string variable b")),
        "{:?}",
        function.errors
    );
}

#[test]
fn number_variable_equality_boolean_is_reported() {
    let source = "// @verified\nfunction f(): number { let n = 1; let b = true; if (n == b) { return 1; } return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("unbound numeric variable b")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_variable_concat_boolean_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let b = true; let u: string = s + b; return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("unbound string variable b")),
        "{:?}",
        function.errors
    );
}

#[test]
fn boolean_variable_concat_string_is_reported() {
    let source = "// @verified\nfunction f(): number { let b = true; let s = \"abc\"; let u: string = b + s; return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("unbound string variable b")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_variable_equality_method_number_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; if (s == s.indexOf(\"a\")) { return 1; } return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method indexOf does not return a string")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_variable_equality_method_boolean_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; if (s == s.startsWith(\"a\")) { return 1; } return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method startsWith does not return a string")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_variable_concat_method_boolean_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let u: string = s + s.startsWith(\"a\"); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method startsWith does not return a string")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_variable_concat_method_number_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let u: string = s + s.indexOf(\"a\"); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method indexOf does not return a string")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_variable_equality_length_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; if (s == s.length) { return 1; } return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("unbound numeric variable s")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_variable_concat_length_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let u: string = s + s.length; return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("unbound numeric variable s")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_variable_equality_char_code_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; if (s == s.charCodeAt(0)) { return 1; } return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method charCodeAt does not return a string")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_variable_concat_char_code_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let u: string = s + s.charCodeAt(0); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method charCodeAt does not return a string")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_variable_equality_locale_compare_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; if (s == s.localeCompare(\"abc\")) { return 1; } return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method localeCompare does not return a string")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_variable_concat_locale_compare_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let u: string = s + s.localeCompare(\"abc\"); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method localeCompare does not return a string")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_variable_equality_boolean_method_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; if (s == s.includes(\"a\")) { return 1; } return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method includes does not return a string")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_variable_concat_boolean_method_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let u: string = s + s.includes(\"a\"); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method includes does not return a string")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_substr_arity_is_checked() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let t: string = s.substr(); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method substr expects 1 to 2 arguments")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_substr_type_is_checked() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let t: string = s.substr(\"a\"); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method substr expects a numeric argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_substr_constant_start_is_checked() {
    let source = "// @verified\nfunction f(i: number): number { let s = \"abc\"; let t: string = s.substr(i, 1); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method substr expects a constant numeric argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_substr_constant_length_is_checked() {
    let source = "// @verified\nfunction f(i: number): number { let s = \"abc\"; let t: string = s.substr(1, i); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method substr expects a constant numeric argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_code_point_at_arity_is_checked() {
    let source =
        "// @verified\nfunction f(): number { let s = \"abc\"; return s.codePointAt(); }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method codePointAt expects 1 argument(s)")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_code_point_at_type_is_checked() {
    let source =
        "// @verified\nfunction f(): number { let s = \"abc\"; return s.codePointAt(\"a\"); }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method codePointAt expects a numeric argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_code_point_at_out_of_bounds_is_reported() {
    let source =
        "// @verified\nfunction f(): number { let s = \"abc\"; return s.codePointAt(3); }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method codePointAt index out of bounds")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_code_point_at_constant_index_is_checked() {
    let source = "// @verified\nfunction f(i: number): number { let s = \"abc\"; return s.codePointAt(i); }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error
                .contains("string method codePointAt expects a constant numeric argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_normalize_arity_is_checked() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let t: string = s.normalize(\"NFC\", \"NFD\"); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method normalize expects 0 to 1 arguments")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_trim_left_arity_is_checked() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let t: string = s.trimLeft(1); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method trimLeft expects 0 argument(s)")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_trim_right_arity_is_checked() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let t: string = s.trimRight(1); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method trimRight expects 0 argument(s)")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_substr_non_ascii_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"đź€\"; let t: string = s.substr(0, 1); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error
                .contains("string method substr is only supported for ASCII strings (s)")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_code_point_at_non_ascii_is_reported() {
    let source =
        "// @verified\nfunction f(): number { let s = \"đź€\"; return s.codePointAt(0); }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error
            .contains("string method codePointAt is only supported for ASCII strings (s)")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_normalize_non_ascii_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"đź€\"; let t: string = s.normalize(); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error
            .contains("string method normalize is only supported for ASCII strings (s)")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_trim_left_non_ascii_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"đź€\"; let t: string = s.trimLeft(); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error
            .contains("string method trimLeft is only supported for ASCII strings (s)")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_trim_right_non_ascii_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"đź€\"; let t: string = s.trimRight(); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error
            .contains("string method trimRight is only supported for ASCII strings (s)")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_code_point_at_negative_index_is_reported() {
    let source =
        "// @verified\nfunction f(): number { let s = \"abc\"; return s.codePointAt(-1); }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method codePointAt index out of bounds")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_substr_unknown_argument_is_checked() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let t: string = s.substr(1, 2, 3); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method substr expects 1 to 2 arguments")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_code_point_at_unknown_argument_is_checked() {
    let source =
        "// @verified\nfunction f(): number { let s = \"abc\"; return s.codePointAt(0, 1); }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method codePointAt expects 1 argument(s)")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_normalize_invalid_form_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let t: string = s.normalize(\"XYZ\"); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error
                .contains("string method normalize expects a valid normalization form")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_trim_left_unknown_argument_is_checked() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let t: string = s.trimLeft(1); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method trimLeft expects 0 argument(s)")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_trim_right_unknown_argument_is_checked() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let t: string = s.trimRight(1); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method trimRight expects 0 argument(s)")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_starts_with_position_type_is_checked() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; if (s.startsWith(\"a\", \"b\")) { return 1; } return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method startsWith expects a numeric argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_starts_with_position_constant_is_checked() {
    let source = "// @verified\nfunction f(i: number): number { let s = \"abc\"; if (s.startsWith(\"a\", i)) { return 1; } return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error
                .contains("string method startsWith expects a constant numeric argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_ends_with_position_type_is_checked() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; if (s.endsWith(\"c\", \"b\")) { return 1; } return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method endsWith expects a numeric argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_ends_with_position_constant_is_checked() {
    let source = "// @verified\nfunction f(i: number): number { let s = \"abc\"; if (s.endsWith(\"c\", i)) { return 1; } return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error
                .contains("string method endsWith expects a constant numeric argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_includes_position_type_is_checked() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; if (s.includes(\"b\", \"a\")) { return 1; } return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method includes expects a numeric argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_includes_position_constant_is_checked() {
    let source = "// @verified\nfunction f(i: number): number { let s = \"abc\"; if (s.includes(\"b\", i)) { return 1; } return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error
                .contains("string method includes expects a constant numeric argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_index_of_position_type_is_checked() {
    let source =
        "// @verified\nfunction f(): number { let s = \"abc\"; return s.indexOf(\"b\", \"a\"); }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method indexOf expects a numeric argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_index_of_position_constant_is_checked() {
    let source = "// @verified\nfunction f(i: number): number { let s = \"abc\"; return s.indexOf(\"b\", i); }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(
            |error| error.contains("string method indexOf expects a constant numeric argument")
        ),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_last_index_of_position_type_is_checked() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; return s.lastIndexOf(\"b\", \"a\"); }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method lastIndexOf expects a numeric argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_last_index_of_position_constant_is_checked() {
    let source = "// @verified\nfunction f(i: number): number { let s = \"abc\"; return s.lastIndexOf(\"b\", i); }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error
                .contains("string method lastIndexOf expects a constant numeric argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_starts_with_extra_argument_is_checked() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; if (s.startsWith(\"a\", 0, 1)) { return 1; } return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method startsWith expects 1 to 2 arguments")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_ends_with_extra_argument_is_checked() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; if (s.endsWith(\"c\", 0, 1)) { return 1; } return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method endsWith expects 1 to 2 arguments")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_includes_extra_argument_is_checked() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; if (s.includes(\"b\", 0, 1)) { return 1; } return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method includes expects 1 to 2 arguments")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_index_of_extra_argument_is_checked() {
    let source =
        "// @verified\nfunction f(): number { let s = \"abc\"; return s.indexOf(\"b\", 0, 1); }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method indexOf expects 1 to 2 arguments")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_last_index_of_extra_argument_is_checked() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; return s.lastIndexOf(\"b\", 0, 1); }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method lastIndexOf expects 1 to 2 arguments")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_starts_with_position_non_ascii_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"đź€\"; if (s.startsWith(\"a\", 0)) { return 1; } return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error
            .contains("string method startsWith is only supported for ASCII strings (s)")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_ends_with_position_non_ascii_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"đź€\"; if (s.endsWith(\"a\", 0)) { return 1; } return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error
            .contains("string method endsWith is only supported for ASCII strings (s)")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_includes_position_non_ascii_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"đź€\"; if (s.includes(\"a\", 0)) { return 1; } return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error
            .contains("string method includes is only supported for ASCII strings (s)")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_index_of_position_non_ascii_is_reported() {
    let source =
        "// @verified\nfunction f(): number { let s = \"đź€\"; return s.indexOf(\"a\", 0); }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error
                .contains("string method indexOf is only supported for ASCII strings (s)")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_last_index_of_position_non_ascii_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"đź€\"; return s.lastIndexOf(\"a\", 0); }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error
            .contains("string method lastIndexOf is only supported for ASCII strings (s)")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_at_arity_is_checked() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let t: string = s.at(); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method at expects 1 argument(s)")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_at_type_is_checked() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let t: string = s.at(\"a\"); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method at expects a numeric argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_at_constant_index_is_checked() {
    let source = "// @verified\nfunction f(i: number): number { let s = \"abc\"; let t: string = s.at(i); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method at expects a constant numeric argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_at_out_of_bounds_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let t: string = s.at(3); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("string method at index out of bounds")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_at_negative_out_of_bounds_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let t: string = s.at(-4); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("string method at index out of bounds")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_at_non_ascii_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"đź€\"; let t: string = s.at(0); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method at is only supported for ASCII strings (s)")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_at_extra_argument_is_checked() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let t: string = s.at(0, 1); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method at expects 1 argument(s)")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_concat_non_string_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let t: string = s.concat(1); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method concat expects a string argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_concat_boolean_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let b = true; let t: string = s.concat(b); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method concat expects a string argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_concat_number_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let n = 1; let t: string = s.concat(n); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method concat expects a string argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_concat_boolean_method_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let t: string = s.concat(s.startsWith(\"a\")); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method concat expects a string argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_concat_number_method_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let t: string = s.concat(s.indexOf(\"a\")); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method concat expects a string argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_concat_length_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let t: string = s.concat(s.length); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method concat expects a string argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_concat_math_call_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let t: string = s.concat(Math.abs(-1)); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method concat expects a string argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_concat_array_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let a: number[] = [1, 2]; let t: string = s.concat(a); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("array variable a used as a value")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_concat_new_error_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let t: string = s.concat(new Error(\"x\")); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method concat expects a string argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_concat_conditional_is_rejected() {
    let source = "// @verified\nfunction f(flag: boolean): number { let s = \"abc\"; let t: string = s.concat(flag ? \"a\" : \"b\"); return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("conditional concat argument should be rejected");
    assert!(
        error.contains("conditional expressions are only supported at the top level"),
        "{error}"
    );
}

#[test]
fn string_method_concat_unknown_method_is_rejected() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let t: string = s.concat(s.foo()); return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("unknown method in concat argument should be rejected");
    assert!(error.contains("unsupported method foo on s"), "{error}");
}

#[test]
fn string_method_concat_non_ascii_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"đź€\"; let t: string = s.concat(\"a\"); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error
                .contains("string method concat is only supported for ASCII strings (s)")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_normalize_form_type_is_checked() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let t: string = s.normalize(1); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method normalize expects a string argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_normalize_form_extra_argument_is_checked() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let t: string = s.normalize(\"NFC\", \"NFD\"); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method normalize expects 0 to 1 arguments")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_normalize_form_non_ascii_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"đź€\"; let t: string = s.normalize(\"NFC\"); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error
            .contains("string method normalize is only supported for ASCII strings (s)")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_normalize_form_conditional_is_rejected() {
    let source = "// @verified\nfunction f(flag: boolean): number { let s = \"abc\"; let t: string = s.normalize(flag ? \"NFC\" : \"NFD\"); return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("conditional normalization form should be rejected");
    assert!(
        error.contains("conditional expressions are only supported at the top level"),
        "{error}"
    );
}

#[test]
fn string_method_normalize_form_unknown_method_is_rejected() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let t: string = s.normalize(s.foo()); return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("unknown method in normalization form should be rejected");
    assert!(error.contains("unsupported method foo on s"), "{error}");
}

#[test]
fn string_method_normalize_form_math_call_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let t: string = s.normalize(Math.abs(-1)); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method normalize expects a string argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_normalize_form_array_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let a: number[] = [1, 2]; let t: string = s.normalize(a); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("array variable a used as a value")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_normalize_form_new_error_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let t: string = s.normalize(new Error(\"x\")); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method normalize expects a string argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_normalize_form_boolean_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let b = true; let t: string = s.normalize(b); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method normalize expects a string argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_normalize_form_number_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let n = 1; let t: string = s.normalize(n); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method normalize expects a string argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_normalize_form_length_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let t: string = s.normalize(s.length); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method normalize expects a string argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_normalize_form_boolean_method_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let t: string = s.normalize(s.startsWith(\"a\")); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method normalize expects a string argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_normalize_form_number_method_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let t: string = s.normalize(s.indexOf(\"a\")); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method normalize expects a string argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_normalize_form_loop_read_invalid_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let form = \"XYZ\"; let sum = 0; // @decreases 3 - sum\n while (sum < 3) { sum = sum + 1; } let t: string = s.normalize(form); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error
                .contains("string method normalize expects a valid normalization form")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_replace_non_string_replacement_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let t: string = s.replace(\"b\", 1); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method replace expects a string argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_replace_all_non_string_replacement_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let t: string = s.replaceAll(\"b\", 1); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method replaceAll expects a string argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_replace_conditional_replacement_is_rejected() {
    let source = "// @verified\nfunction f(flag: boolean): number { let s = \"abc\"; let t: string = s.replace(\"b\", flag ? \"$&\" : \"x\"); return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("conditional replacement should be rejected");
    assert!(
        error.contains("conditional expressions are only supported at the top level"),
        "{error}"
    );
}

#[test]
fn string_method_replace_all_conditional_replacement_is_rejected() {
    let source = "// @verified\nfunction f(flag: boolean): number { let s = \"abc\"; let t: string = s.replaceAll(\"b\", flag ? \"$&\" : \"x\"); return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("conditional replacement should be rejected");
    assert!(
        error.contains("conditional expressions are only supported at the top level"),
        "{error}"
    );
}

#[test]
fn string_method_replace_unknown_method_replacement_is_rejected() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let t: string = s.replace(\"b\", s.foo()); return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("unknown method in replacement should be rejected");
    assert!(error.contains("unsupported method foo on s"), "{error}");
}

#[test]
fn string_method_replace_all_unknown_method_replacement_is_rejected() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let t: string = s.replaceAll(\"b\", s.foo()); return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("unknown method in replacement should be rejected");
    assert!(error.contains("unsupported method foo on s"), "{error}");
}

#[test]
fn string_method_replace_math_call_replacement_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let t: string = s.replace(\"b\", Math.abs(-1)); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method replace expects a string argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_replace_all_math_call_replacement_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let t: string = s.replaceAll(\"b\", Math.abs(-1)); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method replaceAll expects a string argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_replace_array_replacement_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let a: number[] = [1, 2]; let t: string = s.replace(\"b\", a); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("array variable a used as a value")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_replace_all_array_replacement_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let a: number[] = [1, 2]; let t: string = s.replaceAll(\"b\", a); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("array variable a used as a value")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_replace_new_error_replacement_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let t: string = s.replace(\"b\", new Error(\"x\")); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method replace expects a string argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_replace_all_new_error_replacement_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let t: string = s.replaceAll(\"b\", new Error(\"x\")); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method replaceAll expects a string argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_replace_boolean_replacement_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let b = true; let t: string = s.replace(\"b\", b); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method replace expects a string argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_replace_all_boolean_replacement_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let b = true; let t: string = s.replaceAll(\"b\", b); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method replaceAll expects a string argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_replace_number_replacement_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let n = 1; let t: string = s.replace(\"b\", n); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method replace expects a string argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_replace_all_number_replacement_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let n = 1; let t: string = s.replaceAll(\"b\", n); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method replaceAll expects a string argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_replace_length_replacement_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let t: string = s.replace(\"b\", s.length); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method replace expects a string argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_replace_all_length_replacement_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let t: string = s.replaceAll(\"b\", s.length); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method replaceAll expects a string argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_replace_boolean_method_replacement_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let t: string = s.replace(\"b\", s.startsWith(\"a\")); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method replace expects a string argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_replace_all_boolean_method_replacement_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let t: string = s.replaceAll(\"b\", s.startsWith(\"a\")); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method replaceAll expects a string argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_replace_number_method_replacement_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let t: string = s.replace(\"b\", s.indexOf(\"a\")); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method replace expects a string argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_replace_all_number_method_replacement_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let t: string = s.replaceAll(\"b\", s.indexOf(\"a\")); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method replaceAll expects a string argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_array_parameter_is_rejected() {
    let source = "// @verified\nfunction f(a: string[]): number { return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("string array parameter should be rejected");
    assert!(error.contains("array parameters are not supported in f"), "{error}");
}

#[test]
fn string_array_return_is_rejected() {
    let source = "// @verified\nfunction f(): string[] { return [\"a\"]; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("string array return should be rejected");
    assert!(error.contains("array return types are not supported in f"), "{error}");
}

#[test]
fn string_array_assignment_is_supported() {
    let source = "// @verified\nfunction f(): number { let a: string[] = [\"a\"]; a = [\"b\"]; return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(function.errors.is_empty(), "{:?}", function.errors);
}

#[test]
fn string_array_assignment_in_loop_is_reported() {
    let source = "// @verified\nfunction f(flag: boolean): number { let a: string[] = [\"a\"]; while (flag) { a = [\"b\"]; } return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(
            |error| error.contains("string array variable a assigned in loop is not supported")
        ),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_array_element_assignment_is_supported() {
    let source = "// @verified\nfunction f(): number { let a: string[] = [\"a\"]; a[0] = \"b\"; return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(function.errors.is_empty(), "{:?}", function.errors);
}

#[test]
fn string_array_length_assignment_is_rejected() {
    let source = "// @verified\nfunction f(): number { let a: string[] = [\"a\"]; a.length = 0; return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("string array length assignment should be rejected");
    assert!(error.contains("assignment target must be an identifier or array element"), "{error}");
}

#[test]
fn string_array_conditional_initializer_is_rejected() {
    let source = "// @verified\nfunction f(flag: boolean): number { let a: string[] = flag ? [\"a\"] : [\"b\"]; return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("conditional string array initializer should be rejected");
    assert!(error.contains("conditional initializer for a cannot have array type"), "{error}");
}

#[test]
fn string_array_initializer_must_be_array_or_split() {
    let source = "// @verified\nfunction f(): number { let a: string[] = 1; return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("non-array string array initializer should be rejected");
    assert!(
        error.contains("string array initializer for a must be an array literal or split call"),
        "{error}"
    );
}

#[test]
fn string_array_type_mismatch_is_reported() {
    let source = "// @verified\nfunction f(): number { let a: string[] = [1]; return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error
                .contains("type mismatch for a: expected StringArray, got NumberArray")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_array_number_type_mismatch_is_reported() {
    let source = "// @verified\nfunction f(): number { let a: number[] = [\"a\"]; return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error
                .contains("type mismatch for a: expected NumberArray, got StringArray")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_array_index_out_of_bounds_is_reported() {
    let source =
        "// @verified\nfunction f(): number { let a: string[] = [\"a\"]; return a[1].length; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string array index 1 out of bounds for a (length 1)")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_array_index_number_type_is_reported() {
    let source = "// @verified\nfunction f(): number { let a: string[] = [\"a\"]; return a[0]; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("return type mismatch: expected Number, got String")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_array_index_string_type_is_reported() {
    let source = "// @verified\nfunction f(): number { let a: number[] = [1]; let s: string = a[0]; return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("type mismatch for s: expected String, got Number")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_array_value_is_reported() {
    let source =
        "// @verified\nfunction f(): number { let a: string[] = [\"a\"]; let b = a; return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string array variable a used as a value")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_array_for_of_verifies() {
    let source = "// @verified\nfunction f(): number { let a: string[] = [\"a\"]; for (const x of a) { } return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual)
        .expect("for-of over string array variable should lower");
    assert!(!report.has_failures(), "{:?}", report.functions[0].errors);
    assert_eq!(report.functions[0].status, FunctionStatus::Verified);
}

#[test]
fn string_array_index_non_constant_is_rejected() {
    let source = "// @verified\nfunction f(): number { let a: string[] = [\"a\"]; let i = 0; let x = a[i]; return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("non-constant string array index should be rejected");
    assert!(error.contains("array index must be a numeric literal"), "{error}");
}

#[test]
fn string_array_index_negative_is_rejected() {
    let source = "// @verified\nfunction f(): number { let a: string[] = [\"a\"]; let x = a[-1]; return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("negative string array index should be rejected");
    assert!(error.contains("array index must be a numeric literal"), "{error}");
}

#[test]
fn string_array_index_float_is_rejected() {
    let source = "// @verified\nfunction f(): number { let a: string[] = [\"a\"]; let x = a[1.5]; return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("float string array index should be rejected");
    assert!(error.contains("array index must be a non-negative integer"), "{error}");
}

#[test]
fn string_array_index_expression_is_rejected() {
    let source = "// @verified\nfunction f(): number { let a: string[] = [\"a\"]; let x = a[0 + 1]; return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("expression string array index should be rejected");
    assert!(error.contains("array index must be a numeric literal"), "{error}");
}

#[test]
fn string_array_index_string_is_rejected() {
    let source = "// @verified\nfunction f(): number { let a: string[] = [\"a\"]; let x = a[\"0\"]; return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("string array index should be rejected");
    assert!(error.contains("array index must be a numeric literal"), "{error}");
}

#[test]
fn string_array_index_boolean_is_rejected() {
    let source = "// @verified\nfunction f(): number { let a: string[] = [\"a\"]; let x = a[true]; return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("boolean string array index should be rejected");
    assert!(error.contains("array index must be a numeric literal"), "{error}");
}

#[test]
fn string_array_index_conditional_is_rejected() {
    let source = "// @verified\nfunction f(flag: boolean): number { let a: string[] = [\"a\"]; let x = a[flag ? 0 : 1]; return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("conditional string array index should be rejected");
    assert!(error.contains("array index must be a numeric literal"), "{error}");
}

#[test]
fn string_array_index_math_is_rejected() {
    let source = "// @verified\nfunction f(): number { let a: string[] = [\"a\"]; let x = a[Math.abs(0)]; return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("Math call string array index should be rejected");
    assert!(error.contains("array index must be a numeric literal"), "{error}");
}

#[test]
fn string_array_index_user_call_is_rejected() {
    let source = "// @verified\nfunction g(): number { return 0; }\nfunction f(): number { let a: string[] = [\"a\"]; let x = a[g()]; return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("user call string array index should be rejected");
    assert!(error.contains("array index must be a numeric literal"), "{error}");
}

#[test]
fn string_array_index_length_is_rejected() {
    let source = "// @verified\nfunction f(): number { let a: string[] = [\"a\"]; let x = a[a.length]; return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("length string array index should be rejected");
    assert!(error.contains("array index must be a numeric literal"), "{error}");
}

#[test]
fn string_split_arity_is_checked() {
    let source = "// @verified\nfunction f(): number { let s = \"a,b\"; let parts: string[] = s.split(\",\", 2, 3); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method split expects 0 to 2 arguments")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_split_separator_type_is_checked() {
    let source = "// @verified\nfunction f(): number { let s = \"a,b\"; let parts: string[] = s.split(1); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method split expects a string argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_split_limit_type_is_checked() {
    let source = "// @verified\nfunction f(): number { let s = \"a,b\"; let parts: string[] = s.split(\",\", \"2\"); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method split expects a numeric argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_split_limit_constant_is_checked() {
    let source = "// @verified\nfunction f(i: number): number { let s = \"a,b\"; let parts: string[] = s.split(\",\", i); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method split expects a constant numeric argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_split_limit_negative_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"a,b\"; let parts: string[] = s.split(\",\", -1); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method split limit must be non-negative")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_split_limit_too_large_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"a,b\"; let parts: string[] = s.split(\",\", 1001); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method split limit is too large")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_split_non_ascii_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"😀\"; let parts: string[] = s.split(\",\"); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error
                .contains("string method split is only supported for ASCII strings (s)")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_split_separator_conditional_is_rejected() {
    let source = "// @verified\nfunction f(flag: boolean): number { let s = \"a,b\"; let parts: string[] = s.split(flag ? \",\" : \";\"); return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("conditional split separator should be rejected");
    assert!(
        error.contains("conditional expressions are only supported at the top level"),
        "{error}"
    );
}

#[test]
fn string_split_separator_unknown_method_is_rejected() {
    let source = "// @verified\nfunction f(): number { let s = \"a,b\"; let parts: string[] = s.split(s.foo()); return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("unknown method in split separator should be rejected");
    assert!(error.contains("unsupported method foo on s"), "{error}");
}

#[test]
fn string_split_separator_math_call_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"a,b\"; let parts: string[] = s.split(Math.abs(-1)); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method split expects a string argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_split_separator_array_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"a,b\"; let a: number[] = [1]; let parts: string[] = s.split(a); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("array variable a used as a value")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_split_separator_new_error_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"a,b\"; let parts: string[] = s.split(new Error(\"x\")); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method split expects a string argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_split_separator_boolean_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"a,b\"; let parts: string[] = s.split(true); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method split expects a string argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_split_separator_number_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"a,b\"; let parts: string[] = s.split(1); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method split expects a string argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_split_separator_length_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"a,b\"; let parts: string[] = s.split(s.length); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method split expects a string argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_split_separator_boolean_method_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"a,b\"; let parts: string[] = s.split(s.startsWith(\"a\")); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method split expects a string argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_split_separator_number_method_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"a,b\"; let parts: string[] = s.split(s.indexOf(\"a\")); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method split expects a string argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_split_limit_conditional_is_rejected() {
    let source = "// @verified\nfunction f(flag: boolean): number { let s = \"a,b\"; let parts: string[] = s.split(\",\", flag ? 1 : 2); return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("conditional split limit should be rejected");
    assert!(
        error.contains("conditional expressions are only supported at the top level"),
        "{error}"
    );
}

#[test]
fn string_split_limit_unknown_method_is_rejected() {
    let source = "// @verified\nfunction f(): number { let s = \"a,b\"; let parts: string[] = s.split(\",\", s.foo()); return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("unknown method in split limit should be rejected");
    assert!(error.contains("unsupported method foo on s"), "{error}");
}

#[test]
fn string_split_limit_math_call_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"a,b\"; let parts: string[] = s.split(\",\", Math.abs(-1)); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method split expects a constant numeric argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_split_limit_array_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"a,b\"; let a: number[] = [1]; let parts: string[] = s.split(\",\", a); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("array variable a used as a value")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_split_limit_new_error_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"a,b\"; let parts: string[] = s.split(\",\", new Error(\"x\")); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method split expects a numeric argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_split_limit_boolean_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"a,b\"; let parts: string[] = s.split(\",\", true); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method split expects a numeric argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_split_limit_length_is_supported() {
    let source = "// @verified\nfunction f(): number { let s = \"a,b\"; let parts: string[] = s.split(\",\", s.length); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(function.errors.is_empty(), "{:?}", function.errors);
}

#[test]
fn string_split_limit_boolean_method_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"a,b\"; let parts: string[] = s.split(\",\", s.startsWith(\"a\")); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method split expects a numeric argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_split_limit_number_method_is_supported() {
    let source = "// @verified\nfunction f(): number { let s = \"a,b\"; let parts: string[] = s.split(\",\", s.indexOf(\"a\")); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(function.errors.is_empty(), "{:?}", function.errors);
}

#[test]
fn string_split_conditional_is_rejected() {
    let source = "// @verified\nfunction f(flag: boolean): number { let s = \"a,b\"; let parts: string[] = flag ? s.split(\",\") : s.split(\";\"); return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("conditional split initializer should be rejected");
    assert!(error.contains("conditional initializer for parts cannot have array type"), "{error}");
}

#[test]
fn string_split_unknown_method_is_rejected() {
    let source = "// @verified\nfunction f(): number { let s = \"a,b\"; let parts: string[] = s.foo(\",\"); return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("unknown split method should be rejected");
    assert!(error.contains("unsupported method foo on s"), "{error}");
}

#[test]
fn string_split_math_call_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"a,b\"; let parts: string[] = Math.abs(-1); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(
            |error| error.contains("type mismatch for parts: expected StringArray, got Number")
        ),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_split_array_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"a,b\"; let a: number[] = [1]; let parts: string[] = a; return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("number array assigned to string array should be rejected");
    assert!(
        error.contains("string array initializer for parts must be an array literal or split call"),
        "{error}"
    );
}

#[test]
fn string_split_new_error_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"a,b\"; let parts: string[] = new Error(\"x\"); return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("new Error assigned to string array should be rejected");
    assert!(
        error.contains("string array initializer for parts must be an array literal or split call"),
        "{error}"
    );
}

#[test]
fn string_split_boolean_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"a,b\"; let parts: string[] = true; return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("boolean assigned to string array should be rejected");
    assert!(
        error.contains("string array initializer for parts must be an array literal or split call"),
        "{error}"
    );
}

#[test]
fn string_split_number_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"a,b\"; let parts: string[] = 1; return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("number assigned to string array should be rejected");
    assert!(
        error.contains("string array initializer for parts must be an array literal or split call"),
        "{error}"
    );
}

#[test]
fn string_split_length_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"a,b\"; let parts: string[] = s.length; return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("length assigned to string array should be rejected");
    assert!(
        error.contains("string array initializer for parts must be an array literal or split call"),
        "{error}"
    );
}

#[test]
fn string_split_boolean_method_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"a,b\"; let parts: string[] = s.startsWith(\"a\"); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error
                .contains("type mismatch for parts: expected StringArray, got Boolean")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_split_number_method_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"a,b\"; let parts: string[] = s.indexOf(\"a\"); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(
            |error| error.contains("type mismatch for parts: expected StringArray, got Number")
        ),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_array_assignment_type_mismatch_is_reported() {
    let source =
        "// @verified\nfunction f(): number { let a: string[] = [\"a\"]; a = [1]; return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("assignment to a changes its type")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_array_assignment_number_array_is_reported() {
    let source =
        "// @verified\nfunction f(): number { let a: number[] = [1]; a = [\"a\"]; return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("assignment to a changes its type")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_array_assignment_split_type_mismatch_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"a,b\"; let a: number[] = [1]; a = s.split(\",\"); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("assignment to a changes its type")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_array_assignment_split_number_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"a,b\"; let a: string[] = [\"x\"]; a = s.length; return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("assignment to a changes its type")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_array_assignment_conditional_type_mismatch_is_reported() {
    let source = "// @verified\nfunction f(flag: boolean): number { let a: string[] = [\"a\"]; a = flag ? [\"b\"] : [1]; return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("assignment to a changes its type")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_array_assignment_split_conditional_type_mismatch_is_reported() {
    let source = "// @verified\nfunction f(flag: boolean): number { let s = \"a,b\"; let a: string[] = [\"x\"]; a = flag ? s.split(\",\") : s.length; return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("assignment to a changes its type")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_array_assignment_split_loop_rejected() {
    let source = "// @verified\nfunction f(flag: boolean): number { let s = \"a,b\"; let a: string[] = [\"x\"]; while (flag) { a = s.split(\",\"); } return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(
            |error| error.contains("string array variable a assigned in loop is not supported")
        ),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_array_assignment_split_conditional_loop_rejected() {
    let source = "// @verified\nfunction f(flag: boolean): number { let s = \"a,b\"; let a: string[] = [\"x\"]; while (flag) { a = flag ? s.split(\",\") : s.split(\",\"); } return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(
            |error| error.contains("string array variable a assigned in loop is not supported")
        ),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_array_assignment_copy_is_rejected() {
    let source = "// @verified\nfunction f(): number { let a: string[] = [\"a\"]; let b: string[] = a; return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("string array copy should be rejected");
    assert!(
        error.contains("string array initializer for b must be an array literal or split call"),
        "{error}"
    );
}

#[test]
fn string_array_assignment_conditional_expression_loop_rejected() {
    let source = "// @verified\nfunction f(flag: boolean): number { let a: string[] = [\"a\"]; while (flag) { a = flag ? [\"b\"] : [\"c\"]; } return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(
            |error| error.contains("string array variable a assigned in loop is not supported")
        ),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_array_element_assignment_type_is_reported() {
    let source =
        "// @verified\nfunction f(): number { let a: string[] = [\"a\"]; a[0] = 1; return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string array element assignment to a requires a string")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_array_element_assignment_out_of_bounds_is_reported() {
    let source = "// @verified\nfunction f(): number { let a: string[] = [\"a\"]; a[1] = \"b\"; return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string array index 1 out of bounds for a (length 1)")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_array_element_assignment_loop_rejected() {
    let source = "// @verified\nfunction f(flag: boolean): number { let a: string[] = [\"a\"]; while (flag) { a[0] = \"b\"; } return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(
            |error| error.contains("string array variable a assigned in loop is not supported")
        ),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_array_element_assignment_conditional_verifies() {
    let source = "// @ensures result == 1\n// @total\nfunction f(flag: boolean): number { let a: string[] = [\"a\"]; a[0] = flag ? \"b\" : \"c\"; return a[0].length; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual)
        .expect("conditional string array element assignment should lower");
    assert!(!report.has_failures(), "{:?}", report.functions[0].errors);
    assert_eq!(report.functions[0].status, FunctionStatus::Verified);
}

#[test]
fn string_array_element_assignment_split_type_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"a,b\"; let a: string[] = [\"a\"]; a[0] = s.split(\",\"); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string array element assignment to a requires a string")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_array_element_assignment_boolean_is_reported() {
    let source = "// @verified\nfunction f(): number { let a: string[] = [\"a\"]; a[0] = true; return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string array element assignment to a requires a string")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_array_element_assignment_array_is_reported() {
    let source =
        "// @verified\nfunction f(): number { let a: string[] = [\"a\"]; a[0] = [1]; return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string array element assignment to a requires a string")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_array_element_assignment_string_array_is_reported() {
    let source = "// @verified\nfunction f(): number { let a: string[] = [\"a\"]; a[0] = [\"b\"]; return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string array element assignment to a requires a string")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_array_element_assignment_new_error_is_reported() {
    let source = "// @verified\nfunction f(): number { let a: string[] = [\"a\"]; a[0] = new Error(\"x\"); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string array element assignment to a requires a string")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_array_element_assignment_length_is_reported() {
    let source = "// @verified\nfunction f(): number { let a: string[] = [\"a\"]; a[0] = a.length; return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string array element assignment to a requires a string")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_array_element_assignment_boolean_method_is_reported() {
    let source = "// @verified\nfunction f(): number { let a: string[] = [\"a\", \"b\"]; a[0] = a[1].startsWith(\"a\"); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string array element assignment to a requires a string")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_array_element_assignment_number_method_is_reported() {
    let source = "// @verified\nfunction f(): number { let a: string[] = [\"a\", \"b\"]; a[0] = a[1].indexOf(\"a\"); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string array element assignment to a requires a string")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_array_element_assignment_split_conditional_is_reported() {
    let source = "// @verified\nfunction f(flag: boolean): number { let s = \"a,b\"; let a: string[] = [\"a\"]; a[0] = flag ? s.split(\",\") : s.split(\",\"); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual)
        .expect("conditional string array element assignment should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string array element assignment to a requires a string")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_array_element_assignment_conditional_expression_loop_is_reported() {
    let source = "// @verified\nfunction f(flag: boolean): number { let a: string[] = [\"a\"]; while (flag) { a[0] = flag ? \"b\" : \"c\"; } return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual)
        .expect("conditional string array element assignment should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(
            |error| error.contains("string array variable a assigned in loop is not supported")
        ),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_replace_non_ascii_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"😀\"; let t: string = s.replace(\"a\", \"$&\"); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error
                .contains("string method replace is only supported for ASCII strings (s)")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_method_replace_all_non_ascii_is_reported() {
    let source = "// @verified\nfunction f(): number { let s = \"😀\"; let t: string = s.replaceAll(\"a\", \"$&\"); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error
            .contains("string method replaceAll is only supported for ASCII strings (s)")),
        "{:?}",
        function.errors
    );
}

#[test]
fn for_of_string_variable_number_annotation_is_rejected() {
    let source = "// @verified\nfunction f(): number { let count = 0; for (const x: number of [\"a\", \"b\"]) { count = count + 1; } return count; }\n";
    let error = verify_source("forof.ts", source, Mode::Gradual)
        .expect_err("number annotation on string for-of should be rejected");
    assert!(error.contains("for-of loop variable must be a string"), "{error}");
}

#[test]
fn for_of_number_variable_string_annotation_is_rejected() {
    let source = "// @verified\nfunction f(): number { let count = 0; for (const x: string of [1, 2]) { count = count + 1; } return count; }\n";
    let error = verify_source("forof.ts", source, Mode::Gradual)
        .expect_err("string annotation on number for-of should be rejected");
    assert!(error.contains("for-of loop variable must be a number"), "{error}");
}

#[test]
fn for_of_string_boolean_variable_is_rejected() {
    let source = "// @verified\nfunction f(): number { let count = 0; for (const x: boolean of [\"a\", \"b\"]) { count = count + 1; } return count; }\n";
    let error = verify_source("forof.ts", source, Mode::Gradual)
        .expect_err("boolean annotation on string for-of should be rejected");
    assert!(error.contains("for-of loop variable must be a string"), "{error}");
}

#[test]
fn for_of_string_mixed_elements_are_rejected() {
    let source = "// @verified\nfunction f(): number { let count = 0; for (const x of [\"a\", 1]) { count = count + 1; } return count; }\n";
    let error = verify_source("forof.ts", source, Mode::Gradual)
        .expect_err("mixed string/number for-of elements should be rejected");
    assert!(error.contains("for-of array elements must be numbers or strings"), "{error}");
}

#[test]
fn for_of_string_boolean_elements_are_rejected() {
    let source = "// @verified\nfunction f(): number { let count = 0; for (const x of [\"a\", true]) { count = count + 1; } return count; }\n";
    let error = verify_source("forof.ts", source, Mode::Gradual)
        .expect_err("boolean for-of element should be rejected");
    assert!(error.contains("for-of array elements must be numbers or strings"), "{error}");
}

#[test]
fn for_of_string_array_variable_verifies() {
    let source = "// @verified\nfunction f(): number { let a: string[] = [\"a\"]; let count = 0; for (const x of a) { count = count + 1; } return count; }\n";
    let report = verify_source("forof.ts", source, Mode::Gradual)
        .expect("for-of over string array variable should lower");
    assert!(!report.has_failures(), "{:?}", report.functions[0].errors);
    assert_eq!(report.functions[0].status, FunctionStatus::Verified);
}

#[test]
fn for_of_string_loop_annotations_are_rejected() {
    let source = "// @verified\nfunction f(): number {\n  let count = 0;\n  // @invariant count >= 0\n  for (const x of [\"a\", \"b\"]) { count = count + 1; }\n  return count;\n}\n";
    let error = verify_source("forof.ts", source, Mode::Gradual)
        .expect_err("loop annotations on string for-of should be rejected");
    assert!(error.contains("loop annotations on for-of are not supported"), "{error}");
}

#[test]
fn for_of_string_destructuring_is_rejected() {
    let source =
        "// @verified\nfunction f(): number { for (const [x] of [\"a\"]) { } return 0; }\n";
    let error = verify_source("forof.ts", source, Mode::Gradual)
        .expect_err("destructuring in string for-of should be rejected");
    assert!(error.contains("for-of loop variable must be an identifier"), "{error}");
}

#[test]
fn for_of_string_without_declaration_is_rejected() {
    let source =
        "// @verified\nfunction f(): number { let x = \"a\"; for (x of [\"a\"]) { } return 0; }\n";
    let error = verify_source("forof.ts", source, Mode::Gradual)
        .expect_err("for-of without declaration should be rejected");
    assert!(error.contains("for-of initializer must be a variable declaration"), "{error}");
}

#[test]
fn for_await_of_string_array_literal_verifies() {
    let source = "// @ensures result == 1\nasync function f(): number { for await (const x of [\"a\"]) { return x.length; } return 0; }\n";
    let report = verify_source("forof.ts", source, Mode::Gradual).expect("string array literal");
    assert_eq!(report.verified_count(), 1, "{}", format_report(&report));
}

#[test]
fn for_of_string_shadowing_is_reported() {
    let source = "// @verified\nfunction f(): number { let x = 0; for (const x of [\"a\"]) { } return 0; }\n";
    let report = verify_source("forof.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("shadowing variable x is not supported")),
        "{:?}",
        function.errors
    );
}

#[test]
fn for_of_string_loop_variable_number_use_is_reported() {
    let source = "// @verified\nfunction f(): number { for (const x of [\"a\"]) { let n: number = x; } return 0; }\n";
    let report = verify_source("forof.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("type mismatch for n: expected Number, got String")),
        "{:?}",
        function.errors
    );
}

#[test]
fn for_of_string_loop_variable_string_use_is_reported() {
    let source = "// @verified\nfunction f(): number { for (const x of [1, 2]) { let s: string = x; } return 0; }\n";
    let report = verify_source("forof.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("type mismatch for s: expected String, got Number")),
        "{:?}",
        function.errors
    );
}

#[test]
fn for_of_string_loop_variable_boolean_use_is_reported() {
    let source = "// @verified\nfunction f(): number { for (const x of [\"a\"]) { let b: boolean = x; } return 0; }\n";
    let report = verify_source("forof.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("type mismatch for b: expected Boolean, got String")),
        "{:?}",
        function.errors
    );
}

#[test]
fn for_of_string_loop_variable_method_use_is_reported() {
    let source = "// @verified\nfunction f(): number { for (const x of [\"a\"]) { let n: number = x.startsWith(\"a\"); } return 0; }\n";
    let report = verify_source("forof.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("type mismatch for n: expected Number, got Boolean")),
        "{:?}",
        function.errors
    );
}

#[test]
fn for_of_string_loop_variable_number_method_use_is_reported() {
    let source = "// @verified\nfunction f(): number { for (const x of [\"a\"]) { let b: boolean = x.indexOf(\"a\"); } return 0; }\n";
    let report = verify_source("forof.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("type mismatch for b: expected Boolean, got Number")),
        "{:?}",
        function.errors
    );
}

#[test]
fn for_of_string_loop_variable_concat_number_is_reported() {
    let source = "// @verified\nfunction f(): number { for (const x of [\"a\"]) { let n: number = x + 1; } return 0; }\n";
    let report = verify_source("forof.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("unbound numeric variable x")),
        "{:?}",
        function.errors
    );
}

#[test]
fn for_of_string_loop_variable_equality_number_is_reported() {
    let source = "// @verified\nfunction f(): number { for (const x of [\"a\"]) { if (x == 1) { } } return 0; }\n";
    let report = verify_source("forof.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("unbound numeric variable x")),
        "{:?}",
        function.errors
    );
}

#[test]
fn for_of_string_loop_variable_equality_boolean_is_reported() {
    let source = "// @verified\nfunction f(): number { for (const x of [\"a\"]) { if (x == true) { } } return 0; }\n";
    let report = verify_source("forof.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("unbound boolean variable x")),
        "{:?}",
        function.errors
    );
}

#[test]
fn for_of_string_loop_variable_switch_number_is_reported() {
    let source = "// @verified\nfunction f(): number { for (const x of [\"a\"]) { switch (x) { case 1: break; } } return 0; }\n";
    let report = verify_source("forof.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("unbound numeric variable __tsrs_switch")),
        "{:?}",
        function.errors
    );
}

#[test]
fn for_of_string_loop_variable_switch_boolean_is_reported() {
    let source = "// @verified\nfunction f(): number { for (const x of [\"a\"]) { switch (x) { case true: break; } } return 0; }\n";
    let report = verify_source("forof.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("unbound boolean variable __tsrs_switch")),
        "{:?}",
        function.errors
    );
}

#[test]
fn for_of_string_loop_variable_switch_length_is_reported() {
    let source = "// @verified\nfunction f(): number { for (const x of [\"a\"]) { switch (x) { case x.length: break; } } return 0; }\n";
    let report = verify_source("forof.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("unbound numeric variable __tsrs_switch")),
        "{:?}",
        function.errors
    );
}

#[test]
fn for_of_string_loop_variable_switch_boolean_method_is_reported() {
    let source = "// @verified\nfunction f(): number { for (const x of [\"a\"]) { switch (x) { case x.startsWith(\"a\"): break; } } return 0; }\n";
    let report = verify_source("forof.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("unbound boolean variable __tsrs_switch")),
        "{:?}",
        function.errors
    );
}

#[test]
fn for_of_string_loop_variable_switch_number_method_is_reported() {
    let source = "// @verified\nfunction f(): number { for (const x of [\"a\"]) { switch (x) { case x.indexOf(\"a\"): break; } } return 0; }\n";
    let report = verify_source("forof.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("unbound numeric variable __tsrs_switch")),
        "{:?}",
        function.errors
    );
}

#[test]
fn for_of_string_loop_variable_switch_math_is_reported() {
    let source = "// @verified\nfunction f(): number { for (const x of [\"a\"]) { switch (x) { case Math.abs(-1): break; } } return 0; }\n";
    let report = verify_source("forof.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("unbound numeric variable __tsrs_switch")),
        "{:?}",
        function.errors
    );
}

#[test]
fn for_of_string_loop_variable_switch_user_call_is_reported() {
    let source = "// @verified\nfunction g(): number { return 0; }\n// @verified\nfunction f(): number { for (const x of [\"a\"]) { switch (x) { case g(): break; } } return 0; }\n";
    let report = verify_source("forof.ts", source, Mode::Gradual).expect("program should lower");
    let function = report
        .functions
        .iter()
        .find(|function| function.name == "f")
        .expect("f should be reported");
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("unbound numeric variable __tsrs_switch")),
        "{:?}",
        function.errors
    );
}

#[test]
fn for_of_string_loop_variable_switch_conditional_is_rejected() {
    let source = "// @verified\nfunction f(flag: boolean): number { for (const x of [\"a\"]) { switch (x) { case flag ? \"a\" : \"b\": break; } } return 0; }\n";
    let error = verify_source("forof.ts", source, Mode::Gradual)
        .expect_err("conditional switch case should be rejected");
    assert!(
        error.contains("conditional expressions are only supported at the top level"),
        "{error}"
    );
}

#[test]
fn for_of_string_loop_variable_switch_unknown_method_is_rejected() {
    let source = "// @verified\nfunction f(): number { for (const x of [\"a\"]) { switch (x) { case x.foo(): break; } } return 0; }\n";
    let error = verify_source("forof.ts", source, Mode::Gradual)
        .expect_err("unknown method in switch case should be rejected");
    assert!(error.contains("unsupported method foo on x"), "{error}");
}

#[test]
fn for_of_string_loop_variable_switch_array_is_reported() {
    let source = "// @verified\nfunction f(): number { for (const x of [\"a\"]) { switch (x) { case [1]: break; } } return 0; }\n";
    let error = verify_source("forof.ts", source, Mode::Gradual)
        .expect_err("array switch case should be rejected");
    assert!(error.contains("an array is not a boolean expression"), "{error}");
}

#[test]
fn for_of_string_loop_variable_switch_new_error_is_reported() {
    let source = "// @verified\nfunction f(): number { for (const x of [\"a\"]) { switch (x) { case new Error(\"x\"): break; } } return 0; }\n";
    let error = verify_source("forof.ts", source, Mode::Gradual)
        .expect_err("new Error switch case should be rejected");
    assert!(error.contains("new Error is not a boolean expression"), "{error}");
}

#[test]
fn for_of_string_loop_variable_switch_string_array_is_reported() {
    let source = "// @verified\nfunction f(): number { for (const x of [\"a\"]) { switch (x) { case [\"a\"]: break; } } return 0; }\n";
    let error = verify_source("forof.ts", source, Mode::Gradual)
        .expect_err("string array switch case should be rejected");
    assert!(error.contains("a string array is not a boolean expression"), "{error}");
}

#[test]
fn for_of_string_loop_variable_switch_string_literal_length_is_reported() {
    let source = "// @verified\nfunction f(): number { for (const x of [\"a\"]) { switch (x) { case \"a\".length: break; } } return 0; }\n";
    let report = verify_source("forof.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("unbound numeric variable __tsrs_switch")),
        "{:?}",
        function.errors
    );
}

#[test]
fn for_of_string_loop_variable_switch_string_method_length_is_reported() {
    let source = "// @verified\nfunction f(): number { for (const x of [\"a\"]) { switch (x) { case x.toUpperCase().length: break; } } return 0; }\n";
    let report = verify_source("forof.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("unbound numeric variable __tsrs_switch")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_split_nested_literal_arity_is_checked() {
    let source = "// @verified\nfunction f(): number { let parts: string[] = \"a,b\".split(\",\", 2, 3); return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("nested split arity should be checked");
    assert!(error.contains("string method split expects 0 to 2 arguments"), "{error}");
}

#[test]
fn string_split_nested_literal_separator_type_is_checked() {
    let source = "// @verified\nfunction f(): number { let parts: string[] = \"a,b\".split(1); return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("nested split separator type should be checked");
    assert!(error.contains("string method split expects a string argument"), "{error}");
}

#[test]
fn string_split_nested_literal_limit_type_is_checked() {
    let source = "// @verified\nfunction f(): number { let parts: string[] = \"a,b\".split(\",\", \"2\"); return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("nested split limit type should be checked");
    assert!(error.contains("a string is not a numeric expression"), "{error}");
}

#[test]
fn string_split_nested_literal_limit_constant_is_checked() {
    let source = "// @verified\nfunction f(i: number): number { let parts: string[] = \"a,b\".split(\",\", i); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method split expects a constant numeric argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_split_nested_literal_limit_negative_is_reported() {
    let source = "// @verified\nfunction f(): number { let parts: string[] = \"a,b\".split(\",\", -1); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method split limit must be non-negative")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_split_nested_literal_limit_too_large_is_reported() {
    let source = "// @verified\nfunction f(): number { let parts: string[] = \"a,b\".split(\",\", 1001); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method split limit is too large")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_split_nested_literal_non_ascii_is_reported() {
    let source = "// @verified\nfunction f(): number { let parts: string[] = \"😀\".split(\",\"); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains(
            "string method split is only supported for ASCII strings (string expression)"
        )),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_split_nested_literal_separator_conditional_is_rejected() {
    let source = "// @verified\nfunction f(flag: boolean): number { let parts: string[] = \"a,b\".split(flag ? \",\" : \";\"); return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("conditional nested split separator should be rejected");
    assert!(
        error.contains("conditional expressions are only supported at the top level"),
        "{error}"
    );
}

#[test]
fn string_split_nested_literal_separator_math_call_is_reported() {
    let source = "// @verified\nfunction f(): number { let parts: string[] = \"a,b\".split(Math.abs(-1)); return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("Math call nested split separator should be rejected");
    assert!(error.contains("string method split expects a string argument"), "{error}");
}

#[test]
fn string_split_nested_literal_separator_array_is_reported() {
    let source = "// @verified\nfunction f(): number { let a: number[] = [1]; let parts: string[] = \"a,b\".split(a); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("unbound string variable a")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_split_nested_literal_separator_new_error_is_reported() {
    let source = "// @verified\nfunction f(): number { let parts: string[] = \"a,b\".split(new Error(\"x\")); return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("new Error nested split separator should be rejected");
    assert!(error.contains("string method split expects a string argument"), "{error}");
}

#[test]
fn string_split_nested_literal_separator_boolean_is_reported() {
    let source = "// @verified\nfunction f(): number { let parts: string[] = \"a,b\".split(true); return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("boolean nested split separator should be rejected");
    assert!(error.contains("string method split expects a string argument"), "{error}");
}

#[test]
fn string_split_nested_literal_separator_length_is_reported() {
    let source = "// @verified\nfunction f(): number { let parts: string[] = \"a,b\".split(\"a,b\".length); return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("length nested split separator should be rejected");
    assert!(error.contains("string method split expects a string argument"), "{error}");
}

#[test]
fn string_split_nested_literal_separator_boolean_method_is_reported() {
    let source = "// @verified\nfunction f(): number { let parts: string[] = \"a,b\".split(\"a,b\".startsWith(\"a\")); return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("boolean method nested split separator should be rejected");
    assert!(error.contains("string method split expects a string argument"), "{error}");
}

#[test]
fn string_split_nested_literal_separator_number_method_is_reported() {
    let source = "// @verified\nfunction f(): number { let parts: string[] = \"a,b\".split(\"a,b\".indexOf(\"a\")); return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("number method nested split separator should be rejected");
    assert!(error.contains("string method split expects a string argument"), "{error}");
}

#[test]
fn string_split_nested_literal_limit_conditional_is_rejected() {
    let source = "// @verified\nfunction f(flag: boolean): number { let parts: string[] = \"a,b\".split(\",\", flag ? 1 : 2); return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("conditional nested split limit should be rejected");
    assert!(
        error.contains("conditional expressions are only supported at the top level"),
        "{error}"
    );
}

#[test]
fn string_split_nested_literal_limit_math_call_is_reported() {
    let source = "// @verified\nfunction f(): number { let parts: string[] = \"a,b\".split(\",\", Math.abs(-1)); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string method split expects a constant numeric argument")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_split_nested_literal_limit_array_is_reported() {
    let source = "// @verified\nfunction f(): number { let a: number[] = [1]; let parts: string[] = \"a,b\".split(\",\", a); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("unbound numeric variable a")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_split_nested_literal_limit_new_error_is_reported() {
    let source = "// @verified\nfunction f(): number { let parts: string[] = \"a,b\".split(\",\", new Error(\"x\")); return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("new Error nested split limit should be rejected");
    assert!(error.contains("new Error is not a numeric expression"), "{error}");
}

#[test]
fn string_split_nested_literal_limit_boolean_is_reported() {
    let source = "// @verified\nfunction f(): number { let parts: string[] = \"a,b\".split(\",\", true); return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("boolean nested split limit should be rejected");
    assert!(error.contains("expected a numeric expression"), "{error}");
}

#[test]
fn string_split_nested_literal_limit_length_is_supported() {
    let source = "// @verified\nfunction f(): number { let parts: string[] = \"a,b\".split(\",\", \"a,b\".length); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(function.errors.is_empty(), "{:?}", function.errors);
}

#[test]
fn string_split_nested_literal_limit_boolean_method_is_reported() {
    let source = "// @verified\nfunction f(): number { let parts: string[] = \"a,b\".split(\",\", \"a,b\".startsWith(\"a\")); return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("boolean method nested split limit should be rejected");
    assert!(error.contains("expected a numeric expression"), "{error}");
}

#[test]
fn string_split_nested_literal_limit_number_method_is_supported() {
    let source = "// @verified\nfunction f(): number { let parts: string[] = \"a,b\".split(\",\", \"a,b\".indexOf(\"a\")); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(function.errors.is_empty(), "{:?}", function.errors);
}

#[test]
fn string_split_nested_literal_conditional_is_rejected() {
    let source = "// @verified\nfunction f(flag: boolean): number { let parts: string[] = flag ? \"a,b\".split(\",\") : \"a,b\".split(\";\"); return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("conditional nested split initializer should be rejected");
    assert!(error.contains("conditional initializer for parts cannot have array type"), "{error}");
}

#[test]
fn string_split_nested_literal_math_call_is_reported() {
    let source =
        "// @verified\nfunction f(): number { let parts: string[] = Math.abs(-1); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(
            |error| error.contains("type mismatch for parts: expected StringArray, got Number")
        ),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_split_nested_literal_array_is_reported() {
    let source = "// @verified\nfunction f(): number { let a: number[] = [1]; let parts: string[] = a; return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("number array assigned to string array should be rejected");
    assert!(
        error.contains("string array initializer for parts must be an array literal or split call"),
        "{error}"
    );
}

#[test]
fn string_split_nested_literal_new_error_is_reported() {
    let source = "// @verified\nfunction f(): number { let parts: string[] = new Error(\"x\"); return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("new Error assigned to string array should be rejected");
    assert!(
        error.contains("string array initializer for parts must be an array literal or split call"),
        "{error}"
    );
}

#[test]
fn string_split_nested_literal_boolean_is_reported() {
    let source = "// @verified\nfunction f(): number { let parts: string[] = true; return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("boolean assigned to string array should be rejected");
    assert!(
        error.contains("string array initializer for parts must be an array literal or split call"),
        "{error}"
    );
}

#[test]
fn string_split_nested_literal_number_is_reported() {
    let source = "// @verified\nfunction f(): number { let parts: string[] = 1; return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("number assigned to string array should be rejected");
    assert!(
        error.contains("string array initializer for parts must be an array literal or split call"),
        "{error}"
    );
}

#[test]
fn string_split_nested_literal_length_is_reported() {
    let source =
        "// @verified\nfunction f(): number { let parts: string[] = \"a,b\".length; return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("length assigned to string array should be rejected");
    assert!(
        error.contains("string array initializer for parts must be an array literal or split call"),
        "{error}"
    );
}

#[test]
fn string_split_nested_literal_boolean_method_is_reported() {
    let source = "// @verified\nfunction f(): number { let parts: string[] = \"a,b\".startsWith(\"a\"); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error
                .contains("type mismatch for parts: expected StringArray, got Boolean")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_split_nested_literal_number_method_is_reported() {
    let source = "// @verified\nfunction f(): number { let parts: string[] = \"a,b\".indexOf(\"a\"); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(
            |error| error.contains("type mismatch for parts: expected StringArray, got Number")
        ),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_split_result_index_out_of_bounds_is_reported() {
    let source = "// @verified\nfunction f(): number { if (\"a,b\".split(\",\")[2] == \"a\") { return 1; } return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string array index 2 out of bounds (length 2)")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_split_result_index_negative_is_rejected() {
    let source = "// @verified\nfunction f(): number { if (\"a,b\".split(\",\")[-1] == \"a\") { return 1; } return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("negative split result index should be rejected");
    assert!(error.contains("unsupported boolean expression ElementAccessExpression"), "{error}");
}

#[test]
fn string_split_result_index_float_is_rejected() {
    let source = "// @verified\nfunction f(): number { if (\"a,b\".split(\",\")[1.5] == \"a\") { return 1; } return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("float split result index should be rejected");
    assert!(error.contains("unsupported boolean expression ElementAccessExpression"), "{error}");
}

#[test]
fn string_split_result_index_non_constant_is_rejected() {
    let source = "// @verified\nfunction f(): number { let i = 0; if (\"a,b\".split(\",\")[i] == \"a\") { return 1; } return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("non-constant split result index should be rejected");
    assert!(error.contains("unsupported boolean expression ElementAccessExpression"), "{error}");
}

#[test]
fn string_split_result_index_expression_is_rejected() {
    let source = "// @verified\nfunction f(): number { if (\"a,b\".split(\",\")[0 + 1] == \"a\") { return 1; } return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("expression split result index should be rejected");
    assert!(error.contains("unsupported boolean expression ElementAccessExpression"), "{error}");
}

#[test]
fn string_split_result_index_string_is_rejected() {
    let source = "// @verified\nfunction f(): number { if (\"a,b\".split(\",\")[\"0\"] == \"a\") { return 1; } return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("string split result index should be rejected");
    assert!(error.contains("unsupported boolean expression ElementAccessExpression"), "{error}");
}

#[test]
fn string_split_result_index_boolean_is_rejected() {
    let source = "// @verified\nfunction f(): number { if (\"a,b\".split(\",\")[true] == \"a\") { return 1; } return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("boolean split result index should be rejected");
    assert!(error.contains("unsupported boolean expression ElementAccessExpression"), "{error}");
}

#[test]
fn string_split_result_index_conditional_is_rejected() {
    let source = "// @verified\nfunction f(flag: boolean): number { if (\"a,b\".split(\",\")[flag ? 0 : 1] == \"a\") { return 1; } return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("conditional split result index should be rejected");
    assert!(error.contains("unsupported boolean expression ElementAccessExpression"), "{error}");
}

#[test]
fn string_split_result_index_math_is_rejected() {
    let source = "// @verified\nfunction f(): number { if (\"a,b\".split(\",\")[Math.abs(0)] == \"a\") { return 1; } return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("Math split result index should be rejected");
    assert!(error.contains("unsupported boolean expression ElementAccessExpression"), "{error}");
}

#[test]
fn string_split_result_index_user_call_is_rejected() {
    let source = "// @verified\nfunction g(): number { return 0; }\nfunction f(): number { if (\"a,b\".split(\",\")[g()] == \"a\") { return 1; } return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("user call split result index should be rejected");
    assert!(error.contains("unsupported boolean expression ElementAccessExpression"), "{error}");
}

#[test]
fn string_split_result_index_length_is_rejected() {
    let source = "// @verified\nfunction f(): number { if (\"a,b\".split(\",\")[\"a,b\".length] == \"a\") { return 1; } return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("length split result index should be rejected");
    assert!(error.contains("unsupported boolean expression ElementAccessExpression"), "{error}");
}

#[test]
fn string_split_result_index_number_type_is_reported() {
    let source = "// @verified\nfunction f(): number { let n: number = \"a,b\".split(\",\")[0]; return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("type mismatch for n: expected Number, got String")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_split_result_index_boolean_type_is_reported() {
    let source = "// @verified\nfunction f(): number { let b: boolean = \"a,b\".split(\",\")[0]; return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("type mismatch for b: expected Boolean, got String")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_split_result_index_concat_number_is_reported() {
    let source = "// @verified\nfunction f(): number { let n: number = \"a,b\".split(\",\")[0] + 1; return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("string split result plus number should be rejected");
    assert!(error.contains("a string is not a numeric expression"), "{error}");
}

#[test]
fn string_split_result_index_equality_number_is_reported() {
    let source =
        "// @verified\nfunction f(): number { if (\"a,b\".split(\",\")[0] == 1) { } return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("string split result equality with number should be rejected");
    assert!(error.contains("unsupported boolean expression ElementAccessExpression"), "{error}");
}

#[test]
fn string_split_result_index_equality_boolean_is_reported() {
    let source = "// @verified\nfunction f(): number { if (\"a,b\".split(\",\")[0] == true) { } return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("string split result equality with boolean should be rejected");
    assert!(error.contains("unsupported boolean expression ElementAccessExpression"), "{error}");
}

#[test]
fn string_split_result_index_switch_number_is_reported() {
    let source = "// @verified\nfunction f(): number { switch (\"a,b\".split(\",\")[0]) { case 1: break; } return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("unbound numeric variable __tsrs_switch")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_split_result_index_switch_boolean_is_reported() {
    let source = "// @verified\nfunction f(): number { switch (\"a,b\".split(\",\")[0]) { case true: break; } return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("unbound boolean variable __tsrs_switch")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_split_result_index_switch_length_is_reported() {
    let source = "// @verified\nfunction f(): number { switch (\"a,b\".split(\",\")[0]) { case \"a,b\".split(\",\")[0].length: break; } return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("unbound numeric variable __tsrs_switch")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_split_result_index_switch_boolean_method_is_reported() {
    let source = "// @verified\nfunction f(): number { switch (\"a,b\".split(\",\")[0]) { case \"a,b\".split(\",\")[0].startsWith(\"a\"): break; } return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("unbound boolean variable __tsrs_switch")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_split_result_index_switch_number_method_is_reported() {
    let source = "// @verified\nfunction f(): number { switch (\"a,b\".split(\",\")[0]) { case \"a,b\".split(\",\")[0].indexOf(\"a\"): break; } return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("unbound numeric variable __tsrs_switch")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_split_result_index_switch_math_is_reported() {
    let source = "// @verified\nfunction f(): number { switch (\"a,b\".split(\",\")[0]) { case Math.abs(-1): break; } return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("unbound numeric variable __tsrs_switch")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_split_result_index_switch_user_call_is_reported() {
    let source = "// @verified\nfunction g(): number { return 0; }\n// @verified\nfunction f(): number { switch (\"a,b\".split(\",\")[0]) { case g(): break; } return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    let function = report
        .functions
        .iter()
        .find(|function| function.name == "f")
        .expect("f should be reported");
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("unbound numeric variable __tsrs_switch")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_split_result_index_switch_conditional_is_rejected() {
    let source = "// @verified\nfunction f(flag: boolean): number { switch (\"a,b\".split(\",\")[0]) { case flag ? \"a\" : \"b\": break; } return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("conditional switch case should be rejected");
    assert!(
        error.contains("conditional expressions are only supported at the top level"),
        "{error}"
    );
}

#[test]
fn string_split_result_index_switch_array_is_reported() {
    let source = "// @verified\nfunction f(): number { switch (\"a,b\".split(\",\")[0]) { case [1]: break; } return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("array switch case should be rejected");
    assert!(error.contains("an array is not a boolean expression"), "{error}");
}

#[test]
fn string_split_result_index_switch_new_error_is_reported() {
    let source = "// @verified\nfunction f(): number { switch (\"a,b\".split(\",\")[0]) { case new Error(\"x\"): break; } return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("new Error switch case should be rejected");
    assert!(error.contains("new Error is not a boolean expression"), "{error}");
}

#[test]
fn string_split_result_index_switch_string_array_is_reported() {
    let source = "// @verified\nfunction f(): number { switch (\"a,b\".split(\",\")[0]) { case [\"a\"]: break; } return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("string array switch case should be rejected");
    assert!(error.contains("a string array is not a boolean expression"), "{error}");
}

#[test]
fn for_of_number_variable_is_rejected() {
    let source = "// @verified\nfunction f(): number { let n = 1; let sum = 0; for (const x of n) { sum = sum + x; } return sum; }\n";
    let error = verify_source("forof.ts", source, Mode::Gradual)
        .expect_err("for-of over a number variable should be rejected");
    assert!(
        error.contains(
            "for-of iterable must be an array literal, array variable or string variable"
        ),
        "{error}"
    );
}

#[test]
fn for_of_array_variable_element_assignment_is_rejected() {
    let source = "// @verified\nfunction f(): number { let a: number[] = [1, 2]; for (const x of a) { a[0] = 1; } return 0; }\n";
    let error = verify_source("forof.ts", source, Mode::Gradual)
        .expect_err("element assignment to the iterable array should be rejected");
    assert!(
        error.contains("assignment to an element of a inside for-of over a is not supported"),
        "{error}"
    );
}

#[test]
fn for_of_string_array_variable_element_assignment_is_rejected() {
    let source = "// @verified\nfunction f(): number { let a: string[] = [\"a\"]; for (const x of a) { a[0] = \"b\"; } return 0; }\n";
    let error = verify_source("forof.ts", source, Mode::Gradual)
        .expect_err("element assignment to the iterable string array should be rejected");
    assert!(
        error.contains("assignment to an element of a inside for-of over a is not supported"),
        "{error}"
    );
}

#[test]
fn for_of_array_variable_nested_element_assignment_is_rejected() {
    let source = "// @verified\nfunction f(): number { let a: number[] = [1, 2]; for (const x of a) { if (x == 1) { a[0] = 2; } } return 0; }\n";
    let error = verify_source("forof.ts", source, Mode::Gradual)
        .expect_err("nested element assignment to the iterable array should be rejected");
    assert!(
        error.contains("assignment to an element of a inside for-of over a is not supported"),
        "{error}"
    );
}

#[test]
fn for_of_string_variable_index_assignment_is_rejected() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; for (const c of s) { s[0] = \"x\"; } return 0; }\n";
    let report = verify_source("forof.ts", source, Mode::Gradual)
        .expect("for-of over a string variable should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("assignment target s is not an array")),
        "{:?}",
        function.errors
    );
}

#[test]
fn for_of_array_variable_reassignment_is_rejected() {
    let source = "// @verified\nfunction f(): number { let a: number[] = [1]; for (const x of a) { a = [2]; } return 0; }\n";
    let report = verify_source("forof.ts", source, Mode::Gradual)
        .expect("for-of over an array variable should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("array assignment to a is not supported")),
        "{:?}",
        function.errors
    );
}

#[test]
fn for_of_string_array_variable_type_annotation_is_rejected() {
    let source = "// @verified\nfunction f(): number { let a: string[] = [\"a\"]; for (const x: number of a) { } return 0; }\n";
    let error = verify_source("forof.ts", source, Mode::Gradual)
        .expect_err("number annotation on string array for-of should be rejected");
    assert!(error.contains("for-of loop variable must be a string"), "{error}");
}

#[test]
fn for_of_string_variable_type_annotation_is_rejected() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; for (const c: number of s) { } return 0; }\n";
    let error = verify_source("forof.ts", source, Mode::Gradual)
        .expect_err("number annotation on string for-of should be rejected");
    assert!(error.contains("for-of loop variable must be a string"), "{error}");
}

#[test]
fn for_of_array_variable_type_annotation_is_rejected() {
    let source = "// @verified\nfunction f(): number { let a: number[] = [1]; for (const x: string of a) { } return 0; }\n";
    let error = verify_source("forof.ts", source, Mode::Gradual)
        .expect_err("string annotation on number array for-of should be rejected");
    assert!(error.contains("for-of loop variable must be a number"), "{error}");
}

#[test]
fn for_of_string_literal_type_annotation_is_rejected() {
    let source =
        "// @verified\nfunction f(): number { for (const c: number of \"abc\") { } return 0; }\n";
    let error = verify_source("forof.ts", source, Mode::Gradual)
        .expect_err("number annotation on string literal for-of should be rejected");
    assert!(error.contains("for-of loop variable must be a string"), "{error}");
}

#[test]
fn for_of_array_variable_shadowing_is_reported() {
    let source = "// @verified\nfunction f(): number { let x = 1; let a: number[] = [1]; for (const x of a) { } return 0; }\n";
    let report = verify_source("forof.ts", source, Mode::Gradual)
        .expect("for-of over an array variable should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("shadowing variable x is not supported")),
        "{:?}",
        function.errors
    );
}

#[test]
fn for_of_string_variable_shadowing_is_reported() {
    let source = "// @verified\nfunction f(): number { let c = 1; let s = \"abc\"; for (const c of s) { } return 0; }\n";
    let report = verify_source("forof.ts", source, Mode::Gradual)
        .expect("for-of over a string variable should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("shadowing variable c is not supported")),
        "{:?}",
        function.errors
    );
}

#[test]
fn for_of_string_array_variable_shadowing_is_reported() {
    let source = "// @verified\nfunction f(): number { let x = 1; let a: string[] = [\"a\"]; for (const x of a) { } return 0; }\n";
    let report = verify_source("forof.ts", source, Mode::Gradual)
        .expect("for-of over a string array variable should lower");
    let function = &report.functions[0];
    assert!(
        function.errors.iter().any(|error| error.contains("shadowing variable x is not supported")),
        "{:?}",
        function.errors
    );
}

#[test]
fn for_of_array_variable_loop_annotations_are_rejected() {
    let source = "// @verified\nfunction f(): number {\n  let a: number[] = [1];\n  let sum = 0;\n  // @invariant sum >= 0\n  for (const x of a) { sum = sum + x; }\n  return sum;\n}\n";
    let error = verify_source("forof.ts", source, Mode::Gradual)
        .expect_err("loop annotations on array variable for-of should be rejected");
    assert!(error.contains("loop annotations on for-of are not supported"), "{error}");
}

#[test]
fn for_of_string_variable_loop_annotations_are_rejected() {
    let source = "// @verified\nfunction f(): number {\n  let s = \"abc\";\n  let count = 0;\n  // @invariant count >= 0\n  for (const c of s) { count = count + 1; }\n  return count;\n}\n";
    let error = verify_source("forof.ts", source, Mode::Gradual)
        .expect_err("loop annotations on string variable for-of should be rejected");
    assert!(error.contains("loop annotations on for-of are not supported"), "{error}");
}

#[test]
fn for_of_string_array_variable_loop_annotations_are_rejected() {
    let source = "// @verified\nfunction f(): number {\n  let a: string[] = [\"a\"];\n  let count = 0;\n  // @invariant count >= 0\n  for (const x of a) { count = count + 1; }\n  return count;\n}\n";
    let error = verify_source("forof.ts", source, Mode::Gradual)
        .expect_err("loop annotations on string array variable for-of should be rejected");
    assert!(error.contains("loop annotations on for-of are not supported"), "{error}");
}

#[test]
fn for_await_of_array_variable_verifies() {
    let source = "// @ensures result == 1\nasync function f(): number { let a: number[] = [1]; for await (const x of a) { return x; } return 0; }\n";
    let report = verify_source("forof.ts", source, Mode::Gradual).expect("array variable");
    assert_eq!(report.verified_count(), 1, "{}", format_report(&report));
}

#[test]
fn for_await_of_string_variable_verifies() {
    let source = "// @ensures result == 3\nasync function f(): number { let s = \"abc\"; let n = 0; for await (const c of s) { n += c.length; } return n; }\n";
    let report = verify_source("forof.ts", source, Mode::Gradual).expect("string variable");
    assert_eq!(report.verified_count(), 1, "{}", format_report(&report));
}

#[test]
fn for_await_of_string_array_variable_verifies() {
    let source = "// @ensures result\nasync function f(): boolean { let a: string[] = [\"a\"]; for await (const x of a) { return x == \"a\"; } return false; }\n";
    let report = verify_source("forof.ts", source, Mode::Gradual).expect("string array variable");
    assert_eq!(report.verified_count(), 1, "{}", format_report(&report));
}

#[test]
fn for_of_array_variable_without_declaration_is_rejected() {
    let source = "// @verified\nfunction f(): number { let a: number[] = [1]; let x = 0; for (x of a) { } return 0; }\n";
    let error = verify_source("forof.ts", source, Mode::Gradual)
        .expect_err("for-of without a declaration should be rejected");
    assert!(error.contains("for-of initializer must be a variable declaration"), "{error}");
}

#[test]
fn for_of_string_variable_without_declaration_is_rejected() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let c = \"a\"; for (c of s) { } return 0; }\n";
    let error = verify_source("forof.ts", source, Mode::Gradual)
        .expect_err("for-of without a declaration should be rejected");
    assert!(error.contains("for-of initializer must be a variable declaration"), "{error}");
}

#[test]
fn for_of_string_array_variable_without_declaration_is_rejected() {
    let source = "// @verified\nfunction f(): number { let a: string[] = [\"a\"]; let x = \"a\"; for (x of a) { } return 0; }\n";
    let error = verify_source("forof.ts", source, Mode::Gradual)
        .expect_err("for-of without a declaration should be rejected");
    assert!(error.contains("for-of initializer must be a variable declaration"), "{error}");
}

#[test]
fn for_of_array_variable_destructuring_is_rejected() {
    let source = "// @verified\nfunction f(): number { let a: number[] = [1]; for (const [x] of a) { } return 0; }\n";
    let error = verify_source("forof.ts", source, Mode::Gradual)
        .expect_err("for-of destructuring should be rejected");
    assert!(error.contains("for-of loop variable must be an identifier"), "{error}");
}

#[test]
fn for_of_string_variable_destructuring_is_rejected() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; for (const [c] of s) { } return 0; }\n";
    let error = verify_source("forof.ts", source, Mode::Gradual)
        .expect_err("for-of destructuring should be rejected");
    assert!(error.contains("for-of loop variable must be an identifier"), "{error}");
}

#[test]
fn for_of_string_array_variable_destructuring_is_rejected() {
    let source = "// @verified\nfunction f(): number { let a: string[] = [\"a\"]; for (const [x] of a) { } return 0; }\n";
    let error = verify_source("forof.ts", source, Mode::Gradual)
        .expect_err("for-of destructuring should be rejected");
    assert!(error.contains("for-of loop variable must be an identifier"), "{error}");
}

#[test]
fn array_element_assignment_conditional_verifies() {
    let source = "// @ensures flag => result == 5\n// @ensures !flag => result == 7\n// @total\nfunction f(flag: boolean): number { let a: number[] = [1, 2]; a[0] = flag ? 5 : 7; return a[0]; }\n";
    let report = verify_source("array.ts", source, Mode::Gradual)
        .expect("conditional array element assignment should lower");
    assert!(!report.has_failures(), "{:?}", report.functions[0].errors);
    assert_eq!(report.functions[0].status, FunctionStatus::Verified);
}

#[test]
fn string_array_element_assignment_conditional_variable_verifies() {
    let source = "// @ensures result == 1\n// @total\nfunction f(flag: boolean): number { let a: string[] = [\"a\"]; let s = \"x\"; a[0] = flag ? s : \"y\"; return a[0].length; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual)
        .expect("conditional string array element assignment should lower");
    assert!(!report.has_failures(), "{:?}", report.functions[0].errors);
    assert_eq!(report.functions[0].status, FunctionStatus::Verified);
}

#[test]
fn array_element_assignment_conditional_out_of_bounds_is_reported() {
    let source = "// @verified\nfunction f(flag: boolean): number { let a: number[] = [1, 2]; a[2] = flag ? 1 : 2; return 0; }\n";
    let report = verify_source("array.ts", source, Mode::Gradual)
        .expect("conditional array element assignment should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("array index 2 out of bounds for a (length 2)")),
        "{:?}",
        function.errors
    );
}

#[test]
fn array_element_assignment_conditional_type_is_reported() {
    let source = "// @verified\nfunction f(flag: boolean): number { let a: number[] = [1, 2]; a[0] = flag ? 1 : true; return 0; }\n";
    let report = verify_source("array.ts", source, Mode::Gradual)
        .expect("conditional array element assignment should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("array element assignment to a requires a number")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_array_element_assignment_conditional_type_is_reported() {
    let source = "// @verified\nfunction f(flag: boolean): number { let a: string[] = [\"a\"]; a[0] = flag ? \"b\" : 1; return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual)
        .expect("conditional string array element assignment should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("string array element assignment to a requires a string")),
        "{:?}",
        function.errors
    );
}

#[test]
fn array_element_assignment_conditional_loop_is_reported() {
    let source = "// @verified\nfunction f(flag: boolean): number { let a: number[] = [1, 2]; while (flag) { a[0] = flag ? 1 : 2; } return 0; }\n";
    let report = verify_source("array.ts", source, Mode::Gradual)
        .expect("conditional array element assignment should lower");
    let function = &report.functions[0];
    assert!(
        function
            .errors
            .iter()
            .any(|error| error.contains("array variable a assigned in loop is not supported")),
        "{:?}",
        function.errors
    );
}

#[test]
fn array_element_assignment_conditional_nested_is_rejected() {
    let source = "// @verified\nfunction f(flag: boolean, x: number): number { let a: number[] = [1, 2]; a[0] = flag ? (x > 0 ? 1 : 2) : 3; return 0; }\n";
    let error = verify_source("array.ts", source, Mode::Gradual)
        .expect_err("nested conditional element assignment should be rejected");
    assert!(
        error.contains("conditional expressions are only supported at the top level"),
        "{error}"
    );
}

#[test]
fn for_of_inferred_array_variable_verifies() {
    let source = "// @ensures result == 3\n// @total\nfunction f(): number { let a = [1, 2]; let sum = 0; for (const x of a) { sum = sum + x; } return sum; }\n";
    let report = verify_source("forof.ts", source, Mode::Gradual)
        .expect("for-of over an inferred array variable should lower");
    assert!(!report.has_failures(), "{:?}", report.functions[0].errors);
    assert_eq!(report.functions[0].status, FunctionStatus::Verified);
}

#[test]
fn for_of_inferred_string_array_variable_verifies() {
    let source = "// @ensures result == 2\n// @total\nfunction f(): number { let a = [\"a\", \"b\"]; let count = 0; for (const x of a) { count = count + 1; } return count; }\n";
    let report = verify_source("forof.ts", source, Mode::Gradual)
        .expect("for-of over an inferred string array variable should lower");
    assert!(!report.has_failures(), "{:?}", report.functions[0].errors);
    assert_eq!(report.functions[0].status, FunctionStatus::Verified);
}

#[test]
fn for_of_inferred_string_variable_verifies() {
    let source = "// @ensures result == 2\n// @total\nfunction f(): number { let s = \"ab\"; let count = 0; for (const c of s) { count = count + 1; } return count; }\n";
    let report = verify_source("forof.ts", source, Mode::Gradual)
        .expect("for-of over an inferred string variable should lower");
    assert!(!report.has_failures(), "{:?}", report.functions[0].errors);
    assert_eq!(report.functions[0].status, FunctionStatus::Verified);
}
