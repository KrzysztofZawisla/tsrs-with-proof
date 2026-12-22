use tsrs_proof::compiler::ProofCompilerOptions;
use tsrs_proof::ir::Stmt;
use tsrs_proof::kernel::{Formula, Proof};
use tsrs_proof::lower::lower_source;
use tsrs_proof::vc::{
    FunctionCertificate, FunctionStatus, Mode, ProgramCertificate, certificate_for_function,
    certificates_from_json, certificates_to_json, replay_certificate, verify_program,
};
use tsrs_proof::verify::{
    DiagnosticKind, ProjectFile, format_report, proof_diagnostics, verify_project,
    verify_project_with_program, verify_source_diagnostics,
};

/// The proof-front-end tests exercise lowering and verification directly.
/// Public `tsrs_proof::verify::verify_source` is checked by the normal compiler.
fn verify_source(
    file_name: &str,
    source: &str,
    mode: Mode,
) -> Result<tsrs_proof::vc::ProgramReport, String> {
    let program = lower_source(file_name, source)?;
    Ok(verify_program(&program, mode))
}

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
        async function echo(flag: boolean): Promise<boolean> { return await flag; }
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
        async function plain(): Promise<void> { await 0; }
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
        // @total
        // @requires x >= 0
        // @ensures result == x + 1
        async function next(x: number): Promise<number> { return await (x + 1); }
        // @total
        // @ensures result == 2
        async function caller(): Promise<number> { return await next(1); }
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
        async function partial(): Promise<number> { return 1; }
        // @verified
        // @total
        async function total(): Promise<number> { return await partial(); }
        // @verified
        // @never_panics
        async function safe(): Promise<number> { return await partial(); }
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
        async function broken(): Promise<number> { return await 0; }
        // @ensures result == 2
        async function caller(): Promise<number> { return (await broken()) + 1; }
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
            async function positive(x: number): Promise<number> {{ return x; }}
            // @verified
            async function caller(): Promise<void> {{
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
    let source = "// @trusted\nasync function f(await: number): Promise<number> { return 1; }";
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
            "// @trusted\nasync function caller(): Promise<number> {{ {body} return 0; }}\nasync function f(): Promise<number> {{ return 1; }}"
        );
        let error = verify_source("async.ts", &source, Mode::Off).expect_err(body);
        assert!(error.contains("call to async function f must be awaited"), "{body}: {error}");
    }
    let source =
        "async function f(): Promise<number> { return 1; } function sync(): number { return f(); }";
    let error = verify_source("async.ts", source, Mode::Gradual).expect_err(source);
    assert!(error.contains("call to async function f must be awaited"), "{error}");
}

#[test]
fn vc_rejects_an_unawaited_async_call_in_ir() {
    let source = "
        // @verified
        function f(): number { return 1; }
        // @verified
        async function caller(): Promise<number> { return await (f() + 1); }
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
        "async function f(x: Promise<number>): Promise<number> { return await x; }",
        "async function f(): Promise<void> { let x: Promise<boolean> = true; }",
        "async function f(): Promise<void> { try { throw 0; } catch (e: Promise<number>) {} }",
        "async function f(): Promise<Promise<number>> { return 1; }",
        "async function f(): Promise { return 1; }",
        "async function f(): Promise<number, boolean> { return 1; }",
    ] {
        let error = verify_source("async.ts", source, Mode::Gradual).expect_err(source);
        assert!(error.contains("Promise"), "{source}: {error}");
    }
}

#[test]
fn generators_and_async_array_returns_are_rejected() {
    for (source, expected) in [
        ("function* f(): void {}", "generator"),
        ("async function* f(): Promise<void> {}", "generator"),
        ("async function f(): Promise<number[]> { return [1]; }", "array"),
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
            "async function f(): Promise<void> {{\n// {annotation}\nfor await (const x of [1]) {{}}\n}}"
        );
        let error = verify_source("async.ts", &source, Mode::Gradual).expect_err(annotation);
        assert!(error.contains("loop annotations"), "{error}");
    }
    for (array, target) in [("[1]", "a[0]"), ("['a']", "a[0]"), ("[1]", "(await a)[await 0]")] {
        let source = format!(
            "async function f(): Promise<void> {{ let a = {array}; for await (const x of a) {{ {target} = await x; }} }}"
        );
        let error = verify_source("async.ts", &source, Mode::Gradual).expect_err(array);
        assert!(error.contains("assignment to an element of a"), "{error}");
    }
}

#[test]
fn await_does_not_make_an_index_dynamic() {
    let source = "async function f(i: number): Promise<number> { let a = [1]; return a[await i]; }";
    let error = lower_source("async.ts", source).expect_err("awaited dynamic index is rejected");
    assert!(error.contains("awaited dynamic array indices are not supported"), "{error}");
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
fn nested_conditional_expression_verifies() {
    let source =
        "// @verified\nfunction f(x: number): number { let y = (x > 0 ? 1 : 0) + 1; return y; }\n";
    let report =
        verify_source("cond.ts", source, Mode::Gradual).expect("nested conditional should lower");
    assert!(!report.has_failures(), "{:?}", report.functions[0].errors);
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
    let error = verify_source("try.ts", source, Mode::Gradual)
        .expect_err("catch parameter shadowing should be rejected during lowering");
    assert!(error.contains("catch parameter e shadows an existing variable"), "{error}");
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
fn array_non_constant_index_verifies() {
    let source = "// @verified\n// @ensures result == 1\nfunction f(): number { let a: number[] = [1, 2]; let i = 0; return a[i]; }\n";
    let report = verify_source("array.ts", source, Mode::Gradual)
        .expect("non-constant array index should lower");
    assert!(!report.has_failures(), "{:?}", report.functions);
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
    assert!(error.contains("for-of loop variable must not have a type annotation"), "{error}");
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
    let source = "// @ensures result == 3\nasync function f(): Promise<number> { let sum = 0; for await (const x of [1, 2]) { sum = sum + x; } return sum; }\n";
    let report = verify_source("forof.ts", source, Mode::Gradual).expect("array literal");
    assert_eq!(report.verified_count(), 1, "{}", format_report(&report));
}

#[test]
fn string_parameter_length_equality_and_pass_through_verify() {
    let source =
        "// @ensures result == old(s).length\nfunction f(s: string): number { return s.length; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    assert_eq!(report.verified_count(), 1, "{:?}", report.functions);
    let equality = "// @requires s == \"a\"\n// @ensures result\nfunction f(s: string): boolean { return s == \"a\"; }\n";
    let report = verify_source("string.ts", equality, Mode::Gradual).expect("program should lower");
    assert_eq!(report.verified_count(), 1, "{:?}", report.functions);
    let pass_through = "// @verified\nfunction id(s: string): string { return s; }\n// @verified\nfunction caller(): number { let s = id(\"a\"); let t = id(s); return 1; }\n";
    let report = verify_source("string.ts", pass_through, Mode::Gradual)
        .expect("pass-through source should lower");
    assert!(!report.has_failures(), "{:?}", report.functions);
    assert_eq!(report.verified_count(), 2);
}

#[test]
fn string_returns_and_async_string_promises_verify() {
    let source = "// @verified\nfunction f(): string { return \"abc\"; }\n// @verified\nfunction g(s: string): string { return s; }\n// @verified\nasync function h(s: string): Promise<string> { return s; }\n";
    let report =
        verify_source("string.ts", source, Mode::Gradual).expect("string source should lower");
    assert!(!report.has_failures(), "{:?}", report.functions);
    assert_eq!(report.verified_count(), 3);
}

#[test]
fn string_identity_contracts_preserve_parameters() {
    let source =
        "// @verified\n// @ensures result == old(s)\nfunction f(s: string): string { return s; }\n";
    assert!(!verify_source("string.ts", source, Mode::Gradual).unwrap().has_failures());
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
            .any(|error| error.contains("string index 3 out of bounds for s (UTF-16 length 3)")),
        "{:?}",
        function.errors
    );
}

#[test]
fn string_index_non_ascii_uses_utf16_units() {
    let source = "// @verified\n// @ensures result == 55357\nfunction f(): number { let c: string = \"\\uD83D\\uDE00\"[0]; return c.charCodeAt(0); }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    assert!(!report.has_failures(), "{:?}", report.functions[0].errors);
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
fn string_literal_index_verifies() {
    let source =
        "// @verified\nfunction f(): number { let c: string = \"abc\"[1]; return c.length; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual)
        .expect("string literal indexing should lower");
    assert!(!report.has_failures(), "{:?}", report.functions[0].errors);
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
        error.contains("conditional expressions with string branches are not supported"),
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
        error.contains("conditional expressions with string branches are not supported"),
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
fn string_method_code_point_at_uses_utf16_surrogate_pairs() {
    let source = "// @verified\n// @ensures result == 128512\nfunction f(): number { let s = \"\\uD83D\\uDE00\"; return s.codePointAt(0); }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("program should lower");
    assert!(!report.has_failures(), "{:?}", report.functions[0].errors);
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
        error.contains("conditional expressions with string branches are not supported"),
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
        error.contains("conditional expressions with string branches are not supported"),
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
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; let form = \"XYZ\"; let sum = 0; // @decreases 4 - sum\n while (sum < 3) { sum = sum + 1; } let t: string = s.normalize(form); return 0; }\n";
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
        error.contains("conditional expressions with string branches are not supported"),
        "{error}"
    );
}

#[test]
fn string_method_replace_all_conditional_replacement_is_rejected() {
    let source = "// @verified\nfunction f(flag: boolean): number { let s = \"abc\"; let t: string = s.replaceAll(\"b\", flag ? \"$&\" : \"x\"); return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("conditional replacement should be rejected");
    assert!(
        error.contains("conditional expressions with string branches are not supported"),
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
            .any(|error| error.contains("string method split expects 1 to 2 arguments")),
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
        error.contains("conditional expressions with string branches are not supported"),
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
fn string_split_limit_conditional_is_rejected_at_verification() {
    let source = "// @verified\nfunction f(flag: boolean): number { let s = \"a,b\"; let parts: string[] = s.split(\",\", flag ? 1 : 2); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual)
        .expect("conditional numeric split limit should lower");
    assert!(report.has_failures(), "{:?}", report.functions[0].errors);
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
    assert!(error.contains("for-of loop variable must not have a type annotation"), "{error}");
}

#[test]
fn for_of_number_variable_string_annotation_is_rejected() {
    let source = "// @verified\nfunction f(): number { let count = 0; for (const x: string of [1, 2]) { count = count + 1; } return count; }\n";
    let error = verify_source("forof.ts", source, Mode::Gradual)
        .expect_err("string annotation on number for-of should be rejected");
    assert!(error.contains("for-of loop variable must not have a type annotation"), "{error}");
}

#[test]
fn for_of_string_boolean_variable_is_rejected() {
    let source = "// @verified\nfunction f(): number { let count = 0; for (const x: boolean of [\"a\", \"b\"]) { count = count + 1; } return count; }\n";
    let error = verify_source("forof.ts", source, Mode::Gradual)
        .expect_err("boolean annotation on string for-of should be rejected");
    assert!(error.contains("for-of loop variable must not have a type annotation"), "{error}");
}

#[test]
fn for_of_string_mixed_elements_are_rejected() {
    let source = "// @verified\nfunction f(): number { let count = 0; for (const x of [\"a\", 1]) { count = count + 1; } return count; }\n";
    let error = verify_source("forof.ts", source, Mode::Gradual)
        .expect_err("mixed string/number for-of elements should be rejected");
    assert!(
        error.contains("for-of array elements must be numbers, booleans or strings"),
        "{error}"
    );
}

#[test]
fn for_of_boolean_elements_verify() {
    let source = "// @verified\nfunction f(): number { let count = 0; for (const x of [true, false]) { count = count + 1; } return count; }\n";
    let report = verify_source("forof.ts", source, Mode::Gradual)
        .expect("boolean for-of elements should lower");
    assert!(!report.has_failures(), "{:?}", report.functions[0].errors);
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
    let source = "// @ensures result == 1\nasync function f(): Promise<number> { for await (const x of [\"a\"]) { return x.length; } return 0; }\n";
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
        error.contains("conditional expressions with string branches are not supported"),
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
    assert!(error.contains("string method split expects 1 to 2 arguments"), "{error}");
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
        error.contains("conditional expressions with string branches are not supported"),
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
fn string_split_nested_literal_limit_conditional_is_rejected_at_verification() {
    let source = "// @verified\nfunction f(flag: boolean): number { let parts: string[] = \"a,b\".split(\",\", flag ? 1 : 2); return 0; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual)
        .expect("conditional nested split limit should lower");
    assert!(report.has_failures(), "{:?}", report.functions[0].errors);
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
    assert!(error.contains("array index must be a numeric literal"), "{error}");
}

#[test]
fn string_split_result_index_float_is_rejected() {
    let source = "// @verified\nfunction f(): number { if (\"a,b\".split(\",\")[1.5] == \"a\") { return 1; } return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("float split result index should be rejected");
    assert!(error.contains("array index must be a non-negative integer"), "{error}");
}

#[test]
fn string_split_result_index_non_constant_is_rejected() {
    let source = "// @verified\nfunction f(): number { let i = 0; if (\"a,b\".split(\",\")[i] == \"a\") { return 1; } return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("non-constant split result index should be rejected");
    assert!(error.contains("array index must be a numeric literal"), "{error}");
}

#[test]
fn string_split_result_index_expression_is_rejected() {
    let source = "// @verified\nfunction f(): number { if (\"a,b\".split(\",\")[0 + 1] == \"a\") { return 1; } return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("expression split result index should be rejected");
    assert!(error.contains("array index must be a numeric literal"), "{error}");
}

#[test]
fn string_split_result_index_string_is_rejected() {
    let source = "// @verified\nfunction f(): number { if (\"a,b\".split(\",\")[\"0\"] == \"a\") { return 1; } return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("string split result index should be rejected");
    assert!(error.contains("array index must be a numeric literal"), "{error}");
}

#[test]
fn string_split_result_index_boolean_is_rejected() {
    let source = "// @verified\nfunction f(): number { if (\"a,b\".split(\",\")[true] == \"a\") { return 1; } return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("boolean split result index should be rejected");
    assert!(error.contains("array index must be a numeric literal"), "{error}");
}

#[test]
fn string_split_result_index_conditional_is_rejected() {
    let source = "// @verified\nfunction f(flag: boolean): number { if (\"a,b\".split(\",\")[flag ? 0 : 1] == \"a\") { return 1; } return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("conditional split result index should be rejected");
    assert!(error.contains("array index must be a numeric literal"), "{error}");
}

#[test]
fn string_split_result_index_math_is_rejected() {
    let source = "// @verified\nfunction f(): number { if (\"a,b\".split(\",\")[Math.abs(0)] == \"a\") { return 1; } return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("Math split result index should be rejected");
    assert!(error.contains("array index must be a numeric literal"), "{error}");
}

#[test]
fn string_split_result_index_user_call_is_rejected() {
    let source = "// @verified\nfunction g(): number { return 0; }\nfunction f(): number { if (\"a,b\".split(\",\")[g()] == \"a\") { return 1; } return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("user call split result index should be rejected");
    assert!(error.contains("array index must be a numeric literal"), "{error}");
}

#[test]
fn string_split_result_index_length_is_rejected() {
    let source = "// @verified\nfunction f(): number { if (\"a,b\".split(\",\")[\"a,b\".length] == \"a\") { return 1; } return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("length split result index should be rejected");
    assert!(error.contains("array index must be a numeric literal"), "{error}");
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
    assert!(
        error.contains("a string is not a numeric expression")
            || error.contains("a string is not a boolean expression"),
        "{error}"
    );
}

#[test]
fn string_split_result_index_equality_boolean_is_reported() {
    let source = "// @verified\nfunction f(): number { if (\"a,b\".split(\",\")[0] == true) { } return 0; }\n";
    let error = verify_source("string.ts", source, Mode::Gradual)
        .expect_err("string split result equality with boolean should be rejected");
    assert!(error.contains("a string is not a boolean expression"), "{error}");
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
        error.contains("conditional expressions with string branches are not supported"),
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
fn for_of_array_variable_reassignment_uses_snapshot() {
    let source = "// @ensures result == 3\nfunction f(): number { let a: number[] = [1, 2]; let total = 0; for (const x of a) { total += x; a = [100]; } return total; }\n";
    let report = verify_source("forof.ts", source, Mode::Gradual)
        .expect("for-of over an array variable should lower");
    assert!(!report.has_failures(), "{:?}", report.functions[0].errors);
}

#[test]
fn for_of_string_array_variable_type_annotation_is_rejected() {
    let source = "// @verified\nfunction f(): number { let a: string[] = [\"a\"]; for (const x: number of a) { } return 0; }\n";
    let error = verify_source("forof.ts", source, Mode::Gradual)
        .expect_err("number annotation on string array for-of should be rejected");
    assert!(error.contains("for-of loop variable must not have a type annotation"), "{error}");
}

#[test]
fn for_of_string_variable_type_annotation_is_rejected() {
    let source = "// @verified\nfunction f(): number { let s = \"abc\"; for (const c: number of s) { } return 0; }\n";
    let error = verify_source("forof.ts", source, Mode::Gradual)
        .expect_err("number annotation on string for-of should be rejected");
    assert!(error.contains("for-of loop variable must not have a type annotation"), "{error}");
}

#[test]
fn for_of_array_variable_type_annotation_is_rejected() {
    let source = "// @verified\nfunction f(): number { let a: number[] = [1]; for (const x: string of a) { } return 0; }\n";
    let error = verify_source("forof.ts", source, Mode::Gradual)
        .expect_err("string annotation on number array for-of should be rejected");
    assert!(error.contains("for-of loop variable must not have a type annotation"), "{error}");
}

#[test]
fn for_of_string_literal_type_annotation_is_rejected() {
    let source =
        "// @verified\nfunction f(): number { for (const c: number of \"abc\") { } return 0; }\n";
    let error = verify_source("forof.ts", source, Mode::Gradual)
        .expect_err("number annotation on string literal for-of should be rejected");
    assert!(error.contains("for-of loop variable must not have a type annotation"), "{error}");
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
    let source = "// @ensures result == 1\nasync function f(): Promise<number> { let a: number[] = [1]; for await (const x of a) { return x; } return 0; }\n";
    let report = verify_source("forof.ts", source, Mode::Gradual).expect("array variable");
    assert_eq!(report.verified_count(), 1, "{}", format_report(&report));
}

#[test]
fn for_await_of_string_variable_verifies() {
    let source = "// @ensures result == 3\nasync function f(): Promise<number> { let s = \"abc\"; let n = 0; for await (const c of s) { n += c.length; } return n; }\n";
    let report = verify_source("forof.ts", source, Mode::Gradual).expect("string variable");
    assert_eq!(report.verified_count(), 1, "{}", format_report(&report));
}

#[test]
fn for_await_of_string_array_variable_verifies() {
    let source = "// @ensures result\nasync function f(): Promise<boolean> { let a: string[] = [\"a\"]; for await (const x of a) { return x == \"a\"; } return false; }\n";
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
fn array_element_assignment_conditional_nested_verifies() {
    let source = "// @verified\nfunction f(flag: boolean, x: number): number { let a: number[] = [1, 2]; a[0] = flag ? (x > 0 ? 1 : 2) : 3; return a[0]; }\n";
    let report = verify_source("array.ts", source, Mode::Gradual)
        .expect("nested conditional element assignment should lower");
    assert!(!report.has_failures(), "{:?}", report.functions[0].errors);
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

#[test]
fn direct_recursion_is_rejected() {
    let source = "// @ensures result == 0\nfunction f(x: number): number { return f(x); }\n";
    let report = verify_source("recursive.ts", source, Mode::Gradual)
        .expect("recursive source should lower");
    assert_eq!(report.failed_count(), 1);
    assert!(
        report.functions[0]
            .errors
            .iter()
            .any(|error| error.contains("recursive function f is not supported")),
        "{:?}",
        report.functions[0].errors
    );
}

#[test]
fn mutual_recursion_is_rejected() {
    let source = "// @verified\n// @total\nfunction f(): number { return g(); }\n// @verified\n// @total\nfunction g(): number { return f(); }\n";
    let report = verify_source("recursive.ts", source, Mode::Gradual)
        .expect("mutually recursive source should lower");
    assert_eq!(report.failed_count(), 2);
    for function in &report.functions {
        assert!(
            function.errors.iter().any(|error| error.contains("recursive function")),
            "{}: {:?}",
            function.name,
            function.errors
        );
    }
}

#[test]
fn trusted_recursive_function_is_still_trusted() {
    let source =
        "// @trusted\n// @ensures result == 0\nfunction f(x: number): number { return f(x); }\n";
    let report = verify_source("recursive.ts", source, Mode::Gradual)
        .expect("trusted recursive source should lower");
    assert_eq!(report.trusted_count(), 1);
    assert_eq!(report.functions[0].status, FunctionStatus::Trusted);
}

#[test]
fn total_measure_must_decrease_by_at_least_one() {
    let source = "// @verified\n// @total\nfunction f(): number {\n  let i = 1;\n  // @invariant true\n  // @decreases i\n  while (i > 0) { i = i / 2; }\n  return i;\n}\n";
    let report =
        verify_source("measure.ts", source, Mode::Gradual).expect("measure source should lower");
    assert_eq!(report.failed_count(), 1);
    assert!(
        report.functions[0].errors.iter().any(|error| error.contains("loop-decreases")),
        "{:?}",
        report.functions[0].errors
    );
}

#[test]
fn total_measure_must_stay_nonnegative_after_iteration() {
    let source = "// @verified\n// @total\nfunction f(): number {\n  let i = 0;\n  // @invariant true\n  // @decreases -i\n  while (true) { i = i + 1; }\n  return i;\n}\n";
    let report =
        verify_source("measure.ts", source, Mode::Gradual).expect("measure source should lower");
    assert_eq!(report.failed_count(), 1);
    assert!(
        report.functions[0]
            .errors
            .iter()
            .any(|error| error.contains("loop-measure-nonnegative-after")),
        "{:?}",
        report.functions[0].errors
    );
}

#[test]
fn total_integer_measure_still_verifies() {
    let source = "// @verified\n// @total\n// @ensures result == 3\nfunction f(): number {\n  let i = 0;\n  // @invariant i == 0 || i == 1 || i == 2 || i == 3\n  // @decreases 4 - i\n  while (i < 3) { i = i + 1; }\n  return i;\n}\n";
    let report =
        verify_source("measure.ts", source, Mode::Gradual).expect("measure source should lower");
    assert!(!report.has_failures(), "{:?}", report.functions[0].errors);
    assert_eq!(report.functions[0].status, FunctionStatus::Verified);
}

#[test]
fn constant_fraction_division_does_not_truncate() {
    let source = "// @verified\n// @ensures result * 2 == 1\nfunction half(): number { let x = 1 / 2; return x; }\n";
    let report =
        verify_source("measure.ts", source, Mode::Gradual).expect("fraction source should lower");
    assert!(!report.has_failures(), "{:?}", report.functions[0].errors);
    assert_eq!(report.functions[0].status, FunctionStatus::Verified);
}

#[test]
fn loop_invariant_must_hold_for_arbitrary_iterations() {
    let source = "// @verified\n// @ensures result >= 0\nfunction f(): number {\n  let i = 2;\n  // @invariant i >= 0\n  while (i > 0) {\n    if (i == 2) { i = 1; } else { i = -1; }\n  }\n  return i;\n}\n";
    let report = verify_source("loop.ts", source, Mode::Gradual).expect("loop source should lower");
    assert_eq!(report.failed_count(), 1);
    assert!(
        report.functions[0].errors.iter().any(|error| error.contains("loop-invariant")),
        "{:?}",
        report.functions[0].errors
    );
}

#[test]
fn reassigned_parameter_in_postcondition_is_rejected() {
    let source = "// @ensures result == x\nfunction f(x: number): number { x = 1; return x; }\n";
    let error = verify_source("contract.ts", source, Mode::Gradual)
        .expect_err("bare reassigned parameter should be rejected");
    assert!(error.contains("reassigned parameter x"), "{error}");
}

#[test]
fn reassigned_parameter_with_old_is_accepted() {
    let source = "// @ensures result == old(x) + 1\nfunction f(x: number): number { x = x + 1; return x; }\n";
    let report =
        verify_source("contract.ts", source, Mode::Gradual).expect("old(x) should be accepted");
    assert_eq!(report.verified_count(), 1);
}

#[test]
fn unknown_contract_variable_is_rejected() {
    let source =
        "// @ensures result == y\nfunction f(x: number): number { let y = x; return y; }\n";
    let error = verify_source("contract.ts", source, Mode::Gradual)
        .expect_err("local in postcondition should be rejected");
    assert!(error.contains("unknown contract variable y"), "{error}");
}

#[test]
fn result_in_requires_is_rejected() {
    let source = "// @requires result > 0\nfunction f(): number { return 1; }\n";
    let error = verify_source("contract.ts", source, Mode::Gradual)
        .expect_err("result in requires should be rejected");
    assert!(error.contains("result is only allowed in @ensures"), "{error}");
}

#[test]
fn old_in_requires_is_rejected() {
    let source = "// @requires old(x) > 0\nfunction f(x: number): number { return x; }\n";
    let error = verify_source("contract.ts", source, Mode::Gradual)
        .expect_err("old(x) in requires should be rejected");
    assert!(error.contains("old(x) is only allowed in @ensures"), "{error}");
}

#[test]
fn old_of_unknown_parameter_is_rejected() {
    let source = "// @ensures result == old(y)\nfunction f(x: number): number { return x; }\n";
    let error =
        verify_source("contract.ts", source, Mode::Gradual).expect_err("old(y) should be rejected");
    assert!(error.contains("old(y) in @ensures of f refers to an unknown parameter"), "{error}");
}

#[test]
fn contract_parameter_type_mismatch_is_rejected() {
    let source = "// @requires flag > 0\nfunction f(flag: boolean): number { return 0; }\n";
    let error = verify_source("contract.ts", source, Mode::Gradual)
        .expect_err("numeric contract on boolean parameter should be rejected");
    assert!(error.contains("contract variable flag in function f has the wrong type"), "{error}");
}

#[test]
fn function_level_decreases_is_rejected() {
    let source = "// @decreases 1\nfunction f(): number { return 0; }\n";
    let error = verify_source("contract.ts", source, Mode::Gradual)
        .expect_err("function-level @decreases should be rejected");
    assert!(error.contains("function-level @decreases on f is not supported"), "{error}");
}

#[test]
fn fresh_names_do_not_collide_with_source_variables() {
    let source = "// @ensures result == 1\n// @total\nfunction one(): number { return 1; }\n// @ensures result == 2\nfunction f(): number { let call_1 = 2; let r = one(); return call_1; }\n";
    let report = verify_source("fresh.ts", source, Mode::Gradual).expect("source should verify");
    assert!(!report.has_failures(), "{:?}", report.functions);
    assert_eq!(report.verified_count(), 2);
}

#[test]
fn calls_in_short_circuit_right_operand_are_path_sensitive() {
    for operator in ["&&", "||"] {
        let source = format!(
            "// @trusted\n// @ensures x == 0\nfunction g(x: number): number {{ return x; }}\n// @ensures result == 0\nfunction f(flag: boolean): number {{ let x = 0; if (flag {operator} (g(x) == 0)) {{ return 0; }} return x; }}\n"
        );
        let report = verify_source("short.ts", &source, Mode::Gradual)
            .expect("short-circuit calls should lower");
        assert!(!report.has_failures(), "{operator}: {:?}", report.functions);
    }
    let skipped = "// @trusted\n// @requires x >= 1\n// @ensures result >= 1\nfunction g(x: number): number { return x; }\n// @verified\n// @ensures result == 0\nfunction f(): number { if (false && g(0) == 1) { return 1; } return 0; }\n";
    let report =
        verify_source("short-skip.ts", skipped, Mode::Gradual).expect("skipped call lower");
    assert!(!report.has_failures(), "{:?}", report.functions);
}

#[test]
fn calls_inside_try_are_rejected() {
    let source = "// @ensures result == 0\nfunction mayThrow(flag: boolean): number { if (flag) { throw 1; } return 0; }\n// @ensures result == 0\nfunction f(flag: boolean): number { try { return mayThrow(flag); } catch (e: any) { return 1; } }\n";
    let error = verify_source("try.ts", source, Mode::Gradual)
        .expect_err("calls inside try should be rejected at lowering");
    assert!(error.contains("inside a try statement"), "{error}");
}

#[test]
fn top_level_non_function_is_rejected() {
    let source = "const x = 1;\nfunction f(): number { return x; }\n";
    let error = verify_source("top.ts", source, Mode::Gradual)
        .expect_err("top-level variable should be rejected");
    assert!(error.contains("unsupported top-level statement"), "{error}");
}

#[test]
fn named_default_exports_are_supported() {
    let source = "// @verified\nexport default function f(): number { return 1; }\n";
    let report =
        verify_source("top.ts", source, Mode::Gradual).expect("named default export should verify");
    assert!(!report.has_failures(), "{:?}", report.functions);
    let anonymous = "export default function (): number { return 1; }\n";
    let error = verify_source("top.ts", anonymous, Mode::Gradual)
        .expect_err("anonymous default should be rejected");
    assert!(error.contains("anonymous functions"), "{error}");
}

#[test]
fn double_underscore_identifiers_are_supported() {
    let source = "// @verified\n// @ensures result == __x + 1\nfunction __f(__x: number): number {\n  let __y = __x + 1;\n  return __y;\n}\n// @verified\n// @ensures result == 3\nfunction caller(): number { return __f(2); }\n";
    let report = tsrs_proof::verify::verify_source("underscore.ts", source, Mode::Gradual)
        .expect("double-underscore identifiers should check and lower");
    assert!(!report.has_failures(), "{}", format_report(&report));
    assert_eq!(report.verified_count(), 2);
}

#[test]
fn division_inside_try_requires_a_no_panic_contract() {
    let source = "// @ensures result == 1\nfunction f(): number { try { let x = 1 / 0; return 1; } catch { return 2; } }\n";
    let report = verify_source("try.ts", source, Mode::Gradual).expect("try source should lower");
    assert_eq!(report.failed_count(), 1, "{:?}", report.functions);
    assert!(
        report.functions[0].errors.iter().any(|error| error.contains("division-by-zero")),
        "{:?}",
        report.functions[0].errors
    );
}

#[test]
fn division_inside_try_with_total_verifies() {
    let source = "// @total\n// @ensures result == 1\nfunction f(): number { try { let x = 1 / 2; return 1; } catch { return 2; } }\n";
    let report = verify_source("try.ts", source, Mode::Gradual).expect("try source should lower");
    assert!(!report.has_failures(), "{:?}", report.functions);
    assert_eq!(report.verified_count(), 1);
}

#[test]
fn arithmetic_overflow_is_reported_instead_of_wrapping() {
    let source = "// @ensures result == 0\nfunction f(): number {\n  let x = 4294967296;\n  x *= 4294967296;\n  x *= 4294967296;\n  return x * 4294967296;\n}\n";
    let report = verify_source("overflow.ts", source, Mode::Gradual).expect("source should lower");
    assert_eq!(report.failed_count(), 1);
    assert!(
        report.functions[0].errors.iter().any(|error| error.contains("arithmetic overflow")),
        "{:?}",
        report.functions[0].errors
    );
}

#[test]
fn string_literal_values_keep_their_own_quotes() {
    let source = "// @verified\n// @ensures result == 3\nfunction f(): number { let s = \"'a'\"; return s.length; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("source should lower");
    assert!(!report.has_failures(), "{:?}", report.functions);
    assert_eq!(report.verified_count(), 1);
}

#[test]
fn locale_compare_unequal_strings_is_not_folded_lexically() {
    let source = "// @ensures result < 0\nfunction f(): number { let s = \"Z\"; return s.localeCompare(\"a\"); }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("source should lower");
    assert_eq!(report.failed_count(), 1, "{:?}", report.functions);
}

#[test]
fn literal_default_parameters_verify_and_optional_rest_are_rejected() {
    let report = verify_source(
        "params.ts",
        "// @ensures result == old(x)\nfunction f(x: number = 1): number { return x; }\n",
        Mode::Gradual,
    )
    .expect("literal default parameter should verify");
    assert!(!report.has_failures(), "{:?}", report.functions);
    let optional_error =
        verify_source("params.ts", "function f(x?: number): number { return 1; }", Mode::Gradual)
            .expect_err("optional parameter should be rejected");
    assert!(optional_error.contains("optional parameters are not supported"), "{optional_error}");
    let rest_error = verify_source(
        "params.ts",
        "function f(...x: number[]): number { return 0; }",
        Mode::Gradual,
    )
    .expect_err("rest parameter should be rejected");
    assert!(rest_error.contains("rest parameters are not supported"), "{rest_error}");
}

#[test]
fn restricted_calls_are_rejected_even_in_trusted_or_unreachable_code() {
    let trusted = "// @trusted\nfunction g(): number { return 1; }\n// @trusted\nfunction f(): number { try { return g(); } finally { return 0; } }\n";
    let error = verify_source("trusted.ts", trusted, Mode::Gradual)
        .expect_err("trusted call inside try should be rejected at lowering");
    assert!(error.contains("inside a try statement"), "{error}");
    let unreachable = "function g(): number { return 1; }\nfunction f(): number { if (false && g() == 1) { return 1; } return 0; }\n";
    let report = verify_source("unreachable.ts", unreachable, Mode::Gradual)
        .expect("unreachable right-operand call should lower");
    assert!(!report.has_failures(), "{:?}", report.functions);
}

#[test]
fn standalone_total_and_never_panics_functions_are_verified() {
    let source = "// @total\nfunction totalOne(): number { return 1; }\n// @never_panics\nfunction safeOne(): number { return 1; }\n";
    let report = verify_source("mode.ts", source, Mode::Gradual).expect("source should lower");
    assert!(!report.has_failures(), "{:?}", report.functions);
    assert_eq!(report.verified_count(), 2);
}

#[test]
fn never_panics_checks_loop_measures_even_when_the_loop_is_not_total() {
    let source = "// @never_panics\n// @ensures result == 1\nfunction f(): number {\n  // @decreases 1 / 0\n  while (false) {}\n  return 1;\n}\n";
    let report = verify_source("measure.ts", source, Mode::Gradual).expect("source should lower");
    assert_eq!(report.failed_count(), 1, "{:?}", report.functions);
}

#[test]
fn non_total_decreases_measures_are_checked() {
    let source = "// @verified\nfunction f(): number {\n  let i = 0;\n  // @decreases i\n  while (i < 1) { i = i + 1; }\n  return i;\n}\n";
    let report = verify_source("measure.ts", source, Mode::Gradual).expect("source should lower");
    assert_eq!(report.failed_count(), 1, "{:?}", report.functions);
    assert!(
        report.functions[0].errors.iter().any(|error| error.contains("loop-decreases")),
        "{:?}",
        report.functions[0].errors
    );
}

#[test]
fn total_callers_require_explicit_totality_from_trusted_callees() {
    let source = "// @trusted\n// @ensures result == x\nfunction maybe(x: number): number { return x; }\n// @total\n// @ensures result == 1\nfunction caller(): number { return maybe(1); }\n";
    let report = verify_source("total.ts", source, Mode::Gradual).expect("source should lower");
    assert_eq!(report.failed_count(), 1, "{:?}", report.functions);
    assert!(
        report.functions[1]
            .errors
            .iter()
            .any(|error| error.contains("total function calls non-total function maybe")),
        "{:?}",
        report.functions[1].errors
    );
}

#[test]
fn never_panics_callers_require_explicit_no_panic_from_trusted_callees() {
    let source = "// @trusted\n// @ensures result == 1\nfunction g(): number { return 1; }\n// @never_panics\nfunction f(): number { return g(); }\n";
    let report = verify_source("panic.ts", source, Mode::Gradual).expect("source should lower");
    assert_eq!(report.failed_count(), 1, "{:?}", report.functions);
    assert!(
        report.functions[1]
            .errors
            .iter()
            .any(|error| error.contains("never_panics function calls function g that may panic")),
        "{:?}",
        report.functions[1].errors
    );
}

#[test]
fn catch_destructuring_is_rejected_without_panicking() {
    let source =
        "function f(): number { try { throw 1; } catch ({ message }: any) { return 0; } }\n";
    let error = verify_source("try.ts", source, Mode::Gradual)
        .expect_err("catch destructuring should be rejected");
    assert!(error.contains("catch parameter must be an identifier"), "{error}");
}

#[test]
fn pad_start_non_ascii_padding_is_rejected_without_panicking() {
    let source = "// @verified\nfunction f(): number { let s = \"a\"; return s.padStart(2, \"é\").length; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("source should lower");
    assert_eq!(report.failed_count(), 1, "{:?}", report.functions);
    assert!(
        report.functions[0]
            .errors
            .iter()
            .any(|error| error.contains("padStart padding must be ASCII")),
        "{:?}",
        report.functions[0].errors
    );
}

#[test]
fn boolean_contract_equality_verifies() {
    let source = "// @verified\n// @total\n// @ensures result == old(flag)\nfunction id(flag: boolean): boolean { return flag; }\n";
    let report = verify_source("boolean.ts", source, Mode::Gradual).expect("source should lower");
    assert!(!report.has_failures(), "{:?}", report.functions);
    assert_eq!(report.verified_count(), 1);
}

#[test]
fn do_while_condition_can_call_a_user_function() {
    let source = "// @verified\n// @total\nfunction isPositive(n: number): boolean { return n > 0; }\n// @verified\nfunction f(n: number): number { let i = 0; do { i = i + 1; } while (isPositive(n) && i < 1); return i; }\n";
    let report = verify_source("do.ts", source, Mode::Gradual).expect("source should lower");
    assert!(!report.has_failures(), "{:?}", report.functions);
}

#[test]
fn do_while_temp_names_are_unique_for_same_line_loops() {
    let source = "function f(): number { let n = 0; do { n = n + 1; } while (n < 1); do { n = n + 1; } while (n < 2); return n; }\n";
    let program = lower_source("do.ts", source).expect("source should lower");
    let mut names = Vec::new();
    for statement in &program.functions[0].body {
        if let Stmt::Block(statements) = statement {
            for statement in statements {
                if let Stmt::While { first_var: Some(name), .. } = statement {
                    names.push(name.clone());
                }
            }
        }
    }
    assert_eq!(names.len(), 2);
    assert_ne!(names[0], names[1]);
}

#[test]
fn loop_guard_calls_may_rely_on_the_loop_invariant() {
    let source = "// @requires x >= 0\n// @ensures result == x\n// @total\nfunction id(x: number): number { return x; }\n// @verified\nfunction f(): number {\n  let i = 1;\n  // @invariant i >= 0\n  while (id(i) > 0) { return 1; }\n  return 0;\n}\n";
    let report = verify_source("guard.ts", source, Mode::Gradual).expect("source should lower");
    assert!(!report.has_failures(), "{:?}", report.functions);
}

#[test]
fn error_parameter_name_is_reserved() {
    let source = "function f(Error: number): number { return Error; }\n";
    let error = verify_source("reserved.ts", source, Mode::Gradual)
        .expect_err("Error parameter should be rejected");
    assert!(error.contains("is reserved"), "{error}");
}

#[test]
fn raw_split_arity_bypass_is_rejected() {
    let source =
        "// @verified\nfunction f(): number { let s = \"a,b\"; return s.split().length; }\n";
    assert!(verify_source("split.ts", source, Mode::Gradual).is_err());
}

#[test]
fn for_of_break_overridden_by_finally_throw_is_modeled() {
    let source = "// @ensures result == 2\nfunction f(): number {\n  let xs = [1, 2];\n  let n = 0;\n  for (const x of xs) {\n    try {\n      try { break; } finally { throw 1; }\n    } catch {}\n    n++;\n  }\n  return n;\n}\n";
    let report = verify_source("forof.ts", source, Mode::Gradual).expect("source should lower");
    assert!(!report.has_failures(), "{:?}", report.functions);
    assert_eq!(report.verified_count(), 1);
}

#[test]
fn for_of_finally_break_overrides_return() {
    let source = "// @ensures result == 2\nfunction f(): number {\n  let xs = [1];\n  for (const x of xs) {\n    try { return 1; } finally { break; }\n  }\n  return 2;\n}\n";
    let report = verify_source("forof.ts", source, Mode::Gradual).expect("source should lower");
    assert!(!report.has_failures(), "{:?}", report.functions);
    assert_eq!(report.verified_count(), 1);
}

#[test]
fn literal_for_of_control_inside_try_is_rejected() {
    let source = "// @ensures result == 2\nfunction f(): number {\n  for (const x of [1]) {\n    try { break; } finally { return 2; }\n  }\n  return 0;\n}\n";
    let error = verify_source("forof.ts", source, Mode::Gradual)
        .expect_err("literal for-of control inside try should be rejected");
    assert!(error.contains("literal for-of loop"), "{error}");
}

#[test]
fn for_continue_inside_try_is_rejected() {
    let source = "// @ensures result == 0\nfunction f(): number {\n  let i = 0;\n  // @invariant i == 0\n  for (; i < 1; i++) {\n    try { continue; } finally { i = 0; }\n  }\n  return i;\n}\n";
    let error = verify_source("for.ts", source, Mode::Gradual)
        .expect_err("continue inside try in for should be rejected");
    assert!(error.contains("continue inside a try statement in a for loop"), "{error}");
}

#[test]
fn switch_break_inside_try_is_rejected() {
    let source = "// @ensures result == 0\nfunction f(): number {\n  for (const x of [1]) {\n    switch (x) { case 1: try { break; } catch {} }\n    return 1;\n  }\n  return 0;\n}\n";
    let error = verify_source("switch.ts", source, Mode::Gradual)
        .expect_err("switch break inside try should be rejected");
    assert!(error.contains("break inside a nested statement in a switch case"), "{error}");
}

#[test]
fn annotation_does_not_apply_to_later_same_line_statement() {
    let source = "// @ensures result == 0\nfunction f(): number {\n  let i = 0;\n  // @assume i == 0\n  i++; return i;\n}\n";
    let report =
        verify_source("annotation.ts", source, Mode::Gradual).expect("source should lower");
    assert_eq!(report.failed_count(), 1, "{:?}", report.functions);
}

#[test]
fn annotations_do_not_bridge_code_lines_with_block_comments() {
    for source in [
        "// @ensures result == 0\nfunction f(): number {\n  let n = 0;\n  // @assume n == 0\n  n = 1; /* updated */\n  return n;\n}\n",
        "// @ensures result == 0\nfunction f(): number {\n  let n = 0;\n  // @assume n == 0\n  /* updated */ n = 1;\n  return n;\n}\n",
    ] {
        let report =
            verify_source("annotation.ts", source, Mode::Gradual).expect("source should lower");
        assert_eq!(report.failed_count(), 1, "{:?}", report.functions);
    }
}

#[test]
fn unary_plus_on_a_string_is_rejected() {
    let source =
        "function f(): number { switch (+\"01\") { case +\"1\": return 1; default: return 0; } }\n";
    let error = verify_source("unary.ts", source, Mode::Gradual)
        .expect_err("unary plus on a string should be rejected");
    assert!(error.contains("unary plus is only supported on numbers"), "{error}");
}

#[test]
fn escaped_lone_surrogate_length_is_one() {
    let source = "// @ensures result == 1\nfunction f(): number { return \"\\uD800\".length; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("source should lower");
    assert!(!report.has_failures(), "{:?}", report.functions);
    let wrong = "// @ensures result == 3\nfunction f(): number { return \"\\uD800\".length; }\n";
    let report = verify_source("string.ts", wrong, Mode::Gradual).expect("source should lower");
    assert_eq!(report.failed_count(), 1, "{:?}", report.functions);
}

#[test]
fn escaped_lone_surrogate_for_of_iterates_once() {
    let source = "// @ensures result == 1\nfunction f(): number { let n = 0; for (const c of \"\\uD800\") { n = n + 1; } return n; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("source should lower");
    assert!(!report.has_failures(), "{:?}", report.functions);
}

#[test]
fn surrogate_pair_concat_uses_js_length_equality_and_iteration() {
    let source = "// @ensures result == 2\nfunction length(): number { let a = \"\\uD83D\"; let b = \"\\uDE00\"; let s = a + b; return s.length; }\n// @ensures result == 1\nfunction equal(): number { let a = \"\\uD83D\"; let b = \"\\uDE00\"; if ((a + b) == \"😀\") { return 1; } return 0; }\n// @ensures result == 1\nfunction iterate(): number { let a = \"\\uD83D\"; let b = \"\\uDE00\"; let s = a + b; let n = 0; for (const c of s) { n = n + 1; } return n; }\n";
    let report = verify_source("string.ts", source, Mode::Gradual).expect("source should lower");
    assert!(!report.has_failures(), "{:?}", report.functions);
    assert_eq!(report.verified_count(), 3);
}

#[test]
fn catch_math_parameter_is_reserved() {
    let source = "// @verified\nfunction f(): number { try { throw 0; } catch (Math: any) { return Math.PI > 0 ? 1 : 0; } }\n";
    let error = verify_source("catch.ts", source, Mode::Gradual)
        .expect_err("catch Math parameter should be reserved");
    assert!(error.contains("is reserved"), "{error}");
}

#[test]
fn finally_block_locals_do_not_leak() {
    let source = "// @ensures result == 2\nfunction f(): number {\n  try {} finally { let y = 2; }\n  return y;\n}\n";
    let report = verify_source("finally.ts", source, Mode::Gradual).expect("source should lower");
    assert_eq!(report.failed_count(), 1, "{:?}", report.functions);
}

#[test]
fn standalone_total_and_never_panics_chains_are_declared() {
    let source = "// @total\nfunction g(): number { return 1; }\n// @total\nfunction f(): number { return g(); }\n// @never_panics\nfunction h(): number { return 1; }\n// @never_panics\nfunction i(): number { return h(); }\n";
    let report = verify_source("mode.ts", source, Mode::Gradual).expect("source should lower");
    assert!(!report.has_failures(), "{:?}", report.functions);
    assert_eq!(report.verified_count(), 4);
}

#[test]
fn negative_do_while_measure_is_rejected() {
    let source = "// @verified\nfunction f(): number {\n  // @decreases -1\n  do { break; } while (false);\n  return 0;\n}\n";
    let report = verify_source("measure.ts", source, Mode::Gradual).expect("source should lower");
    assert_eq!(report.failed_count(), 1, "{:?}", report.functions);
    assert!(
        report.functions[0].errors.iter().any(|error| error.contains("loop-measure-nonnegative")),
        "{:?}",
        report.functions[0].errors
    );
}

#[test]
fn assertion_before_an_if_block_is_not_dropped() {
    let source = "// @verified\nfunction f(): number {\n  if (true)\n    // @assert false\n  {\n    return 1;\n  }\n  return 0;\n}\n";
    let report = verify_source("assert.ts", source, Mode::Gradual).expect("source should lower");
    assert_eq!(report.failed_count(), 1, "{:?}", report.functions);
}

#[test]
fn minimum_integer_division_overflow_is_reported() {
    let mut source = String::from("// @verified\nfunction f(): number { let x = -1;");
    for _ in 0..127 {
        source.push_str(" x = x * 2;");
    }
    source.push_str(" let y = -1; return x / y; }\n");
    let report = verify_source("overflow.ts", &source, Mode::Gradual).expect("source should lower");
    assert_eq!(report.failed_count(), 1, "{:?}", report.functions);
    assert!(
        report.functions[0].errors.iter().any(|error| error.contains("arithmetic overflow")),
        "{:?}",
        report.functions[0].errors
    );
}

#[test]
fn this_parameter_is_rejected() {
    let source = "function f(this: number): number { return 1; }\n";
    let error = verify_source("this.ts", source, Mode::Gradual)
        .expect_err("this parameter should be rejected");
    assert!(error.contains("reserved") || error.contains("parameter"), "{error}");
}

#[test]
fn empty_literal_for_of_still_validates_restricted_calls() {
    let source = "// @trusted\nfunction g(): number { return 1; }\n// @trusted\nfunction f(): number { for (const x of []) { try { g(); } catch {} } return 0; }\n";
    let error = verify_source("forof.ts", source, Mode::Gradual)
        .expect_err("empty literal for-of must still reject restricted calls");
    assert!(error.contains("inside a try statement"), "{error}");
}

#[test]
fn do_while_with_unreachable_normal_exit_does_not_produce_spurious_path() {
    let source = "// @ensures result == 1\nfunction f(): number {\n  do { return 1; } while (false);\n  return 0;\n}\n";
    let report = verify_source("do.ts", source, Mode::Gradual).expect("source should lower");
    assert!(!report.has_failures(), "{:?}", report.functions);
    assert_eq!(report.verified_count(), 1);
}

#[test]
fn boolean_inequality_contract_verifies() {
    let source = "// @verified\n// @total\n// @ensures result != old(flag)\nfunction notFlag(flag: boolean): boolean { return !flag; }\n";
    let report = verify_source("boolean.ts", source, Mode::Gradual).expect("source should lower");
    assert!(!report.has_failures(), "{:?}", report.functions);
    assert_eq!(report.verified_count(), 1);
}

#[test]
fn function_certificate_replays_and_rejects_tampering() {
    let source = "// @requires x >= 0\n// @ensures result >= 0\n// @total\nfunction abs(x: number): number { if (x < 0) { return -x; } return x; }\n";
    let program = lower_source("cert.ts", source).expect("source should lower");
    let function = &program.functions[0];
    let certificate = certificate_for_function(function, &program, Mode::Strict)
        .expect("verified function should yield a certificate");
    assert_eq!(certificate.function, "abs");
    assert!(!certificate.obligations.is_empty());
    replay_certificate(function, &program, Mode::Strict, &certificate)
        .expect("valid certificate should replay");

    let mut wrong_goal = certificate.clone();
    wrong_goal.obligations[0].goal = Formula::False;
    assert!(replay_certificate(function, &program, Mode::Strict, &wrong_goal).is_err());

    let mut wrong_context = certificate.clone();
    wrong_context.obligations[0].context.push(Formula::False);
    assert!(replay_certificate(function, &program, Mode::Strict, &wrong_context).is_err());

    let mut wrong_proof = certificate.clone();
    wrong_proof.obligations[0].proof = Proof::TrueIntro;
    assert!(replay_certificate(function, &program, Mode::Strict, &wrong_proof).is_err());

    let mut wrong_ir = certificate.clone();
    wrong_ir.function_ir.line += 1;
    assert!(replay_certificate(function, &program, Mode::Strict, &wrong_ir).is_err());
    let mut changed_function = function.clone();
    changed_function.line += 1;
    assert!(certificate_for_function(&changed_function, &program, Mode::Strict).is_err());

    let mut wrong_name = certificate;
    wrong_name.function = "other".to_owned();
    assert!(replay_certificate(function, &program, Mode::Strict, &wrong_name).is_err());

    let failed_source = "// @ensures result == 0\nfunction f(): number { return 1; }\n";
    let failed_program = lower_source("cert.ts", failed_source).expect("source should lower");
    assert!(
        certificate_for_function(&failed_program.functions[0], &failed_program, Mode::Gradual)
            .is_err()
    );
}

#[test]
fn annotations_do_not_leak_across_unicode_line_terminators() {
    for separator in ["\r", "\r\n", "\u{2028}", "\u{2029}"] {
        let source = format!(
            "// @ensures result == 0\nfunction f(): number {{\n  let n = 0;\n  // @assume n == 0\n  // note{separator}n = 1;\n  return n;\n}}\n"
        );
        let report =
            verify_source("annotation.ts", &source, Mode::Gradual).expect("source should lower");
        assert_eq!(report.failed_count(), 1, "{separator:?}: {:?}", report.functions);
    }
}

#[test]
fn assertion_before_a_catch_block_is_not_dropped() {
    let source = "// @verified\nfunction f(): number {\n  try { throw 1; } catch\n    // @assert false\n  { return 2; }\n}\n";
    let report = verify_source("catch.ts", source, Mode::Gradual).expect("source should lower");
    assert_eq!(report.failed_count(), 1, "{:?}", report.functions);
}

#[test]
fn block_scoped_types_do_not_leak_between_blocks() {
    let source = "// @ensures result == 2\nfunction f(): number {\n  let n = 0;\n  { const xs = [1, 2]; for (const x of xs) { xs[1] = 9; n = x; } }\n  { const xs = \"a\"; }\n  return n;\n}\n";
    let error = verify_source("shadow.ts", source, Mode::Gradual)
        .expect_err("mutating the iterated array must be rejected");
    assert!(error.contains("assignment to an element"), "{error}");
    let unary = "// @ensures result == 2\nfunction f(): number {\n  let n = 0;\n  for (const x of [\"01\"]) {\n    let y = +x;\n    n = y.toString().length;\n  }\n  for (const x of [1]) {}\n  return n;\n}\n";
    let error = verify_source("shadow.ts", unary, Mode::Gradual)
        .expect_err("unary plus on a string loop variable must be rejected");
    assert!(error.contains("unary plus"), "{error}");
    let trusted = "// @trusted\nfunction f(s: string): number { let x = +s + 1; return x; }\n";
    let error = lower_source("trusted.ts", trusted)
        .expect_err("trusted bodies must not silently erase unary plus");
    assert!(error.contains("unary plus"), "{error}");
}

#[test]
fn block_comments_do_not_move_annotations_across_code() {
    let source = "// @ensures result == 0\nfunction f(): number {\n  let n = 0;\n  // @assume n == 0\n  /* note\n  // */ n = 1;\n  return n;\n}\n";
    let report = verify_source("comments.ts", source, Mode::Gradual).expect("source should lower");
    assert_eq!(report.failed_count(), 1, "{:?}", report.functions);
    let source =
        "// @verified\nfunction f(): number {\n  // @assert false\n  /* note */ return 1;\n}\n";
    let report = verify_source("comments.ts", source, Mode::Gradual).expect("source should lower");
    assert_eq!(report.failed_count(), 1, "{:?}", report.functions);
}

#[test]
fn certificates_reject_failed_and_transitive_dependencies() {
    let direct = "// @ensures result == 1\nfunction g(): number { return 0; }\n// @ensures result == 1\nfunction f(): number { return g(); }\n";
    let program = lower_source("deps.ts", direct).expect("source should lower");
    let f = program.functions.iter().find(|function| function.name == "f").expect("f");
    let error = certificate_for_function(f, &program, Mode::Gradual)
        .expect_err("failed dependency must block a certificate");
    assert!(error.contains("not verified") || error.contains("depends on"), "{error}");
    let transitive = "// @ensures result == 1\nfunction g(): number { return 0; }\n// @ensures result == 1\nfunction h(): number { return g(); }\n// @ensures result == 1\nfunction f(): number { return h(); }\n";
    let program = lower_source("deps.ts", transitive).expect("source should lower");
    let f = program.functions.iter().find(|function| function.name == "f").expect("f");
    assert!(certificate_for_function(f, &program, Mode::Gradual).is_err());
}

#[test]
fn certificates_include_dependency_and_trust_assumptions() {
    let verified = "// @verified\n// @requires x >= 0\n// @ensures result >= 0\nfunction g(x: number): number { return x; }\n// @verified\n// @requires x >= 0\n// @ensures result >= 0\nfunction f(x: number): number { return g(x); }\n";
    let program = lower_source("deps.ts", verified).expect("source should lower");
    let f = program.functions.iter().find(|function| function.name == "f").expect("f");
    let certificate = certificate_for_function(f, &program, Mode::Gradual).expect("certificate");
    assert_eq!(certificate.dependencies.len(), 1);
    assert_eq!(certificate.dependencies[0].function, "g");
    replay_certificate(f, &program, Mode::Gradual, &certificate)
        .expect("dependency certificate should replay");
    let mut tampered = certificate;
    tampered.dependencies[0].obligations[0].proof = Proof::TrueIntro;
    assert!(replay_certificate(f, &program, Mode::Gradual, &tampered).is_err());
    let trusted = "// @trusted\n// @ensures result == 1\nfunction g(): number { return 1; }\n// @verified\n// @ensures result == 1\nfunction f(): number { return g(); }\n";
    let program = lower_source("deps.ts", trusted).expect("source should lower");
    let f = program.functions.iter().find(|function| function.name == "f").expect("f");
    let certificate =
        certificate_for_function(f, &program, Mode::Gradual).expect("trusted certificate");
    assert_eq!(certificate.trusted_dependencies, vec!["g".to_owned()]);
    assert!(certificate.dependencies.is_empty());
    replay_certificate(f, &program, Mode::Gradual, &certificate)
        .expect("trusted dependency should replay");
    let mut tampered = certificate;
    tampered.trusted_dependencies.clear();
    assert!(replay_certificate(f, &program, Mode::Gradual, &tampered).is_err());
}

#[test]
fn certificate_replay_rejects_missing_or_reordered_obligations() {
    let source = "// @verified\n// @requires x >= 0\n// @ensures result >= 0\nfunction f(x: number): number {\n  // @assert x >= 0\n  return x;\n}\n";
    let program = lower_source("cert.ts", source).expect("source should lower");
    let f = &program.functions[0];
    let certificate = certificate_for_function(f, &program, Mode::Gradual).expect("certificate");
    assert!(certificate.obligations.len() >= 2);
    let mut reordered = certificate.clone();
    reordered.obligations.swap(0, 1);
    assert!(replay_certificate(f, &program, Mode::Gradual, &reordered).is_err());
    let mut missing = certificate;
    missing.obligations.pop();
    assert!(replay_certificate(f, &program, Mode::Gradual, &missing).is_err());
}

#[test]
fn diagnostics_are_categorized_by_stage() {
    let checker = verify_source_diagnostics(
        "bad.ts",
        "function f(): number { return \"x\"; }",
        Mode::Gradual,
    )
    .expect_err("checker error");
    assert!(checker.iter().all(|diagnostic| diagnostic.kind == DiagnosticKind::Checker));
    let lowering = verify_source_diagnostics("bad.ts", "class A {}", Mode::Gradual)
        .expect_err("lowering error");
    assert_eq!(lowering[0].kind, DiagnosticKind::Lowering);
    let (_, report) = verify_source_diagnostics(
        "bad.ts",
        "// @verified\n// @ensures result == 0\nfunction f(): number { return 1; }\n",
        Mode::Gradual,
    )
    .expect("proof stage should return a report");
    let proof = proof_diagnostics(&report);
    assert!(proof.iter().any(|diagnostic| diagnostic.kind == DiagnosticKind::Proof));
    assert!(
        proof.iter().any(|diagnostic| diagnostic.message.contains("ensures obligation failed")),
        "{proof:?}"
    );
    let (_, strict_report) = verify_source_diagnostics(
        "strict.ts",
        "function g(): number { return 1; }\n",
        Mode::Strict,
    )
    .expect("strict proof stage should return a report");
    let strict_diagnostics = proof_diagnostics(&strict_report);
    assert!(
        strict_diagnostics.iter().any(|diagnostic| diagnostic.message.contains("not verified")),
        "{strict_diagnostics:?}"
    );
}

#[test]
fn template_literal_type_data_is_not_an_annotation() {
    let source = "// @ensures result == 0\nfunction f(): number {\n  type T = `${`/*`}\n// @assume false\n`;\n  /**/\n  return 1;\n}\n";
    let report = verify_source("template.ts", source, Mode::Gradual)
        .expect("template literal type should lower");
    assert_eq!(report.failed_count(), 1, "{:?}", report.functions);
}

#[test]
fn scanner_handles_nbsp_and_escaped_line_separators_in_annotations() {
    let nbsp = "// @verified\nfunction f(): number {\n\u{00A0}// @assert false\n  return 1;\n}\n";
    let report = verify_source("nbsp.ts", nbsp, Mode::Gradual).expect("nbsp source should lower");
    assert_eq!(report.failed_count(), 1, "{:?}", report.functions);
    let escaped = "// @verified\nfunction f(): number {\n  let s = \"a\\\u{2028}b\";\n  // @assert false\n  return 1;\n}\n";
    let report =
        verify_source("escaped.ts", escaped, Mode::Gradual).expect("escaped source should lower");
    assert_eq!(report.failed_count(), 1, "{:?}", report.functions);
}

#[test]
fn switch_case_lexical_declarations_are_rejected() {
    let source = "// @ensures result == 1\nfunction f(): number {\n  let x = 0;\n  let n = 1;\n  try {\n    switch (n) {\n      case 0: let x = 2; break;\n      default: x = 1;\n    }\n  } catch { return 2; }\n  return x;\n}\n";
    let error = verify_source("switch.ts", source, Mode::Gradual)
        .expect_err("case-level lexical declarations should be rejected");
    assert!(error.contains("lexical declarations inside switch cases"), "{error}");
}

#[test]
fn zero_iteration_loop_checks_entry_measure() {
    let source = "// @ensures result == 0\nfunction f(): number {\n  try {\n    // @decreases -1\n    while (false) {}\n    return 0;\n  } catch { return 1; }\n}\n";
    let report = verify_source("measure.ts", source, Mode::Gradual).expect("source should lower");
    assert_eq!(report.failed_count(), 1, "{:?}", report.functions);
}

#[test]
fn catch_parameter_shadowing_blocks_unary_plus_erasure() {
    let source = "// @trusted\nfunction f(x: number): number { try { throw \"2\"; } catch (x: any) { return +x; } }\n";
    let error =
        lower_source("catch.ts", source).expect_err("catch parameter shadowing should be rejected");
    assert!(error.contains("catch parameter x shadows an existing variable"), "{error}");
}

#[test]
fn classic_for_increment_does_not_capture_body_declaration() {
    let source = "// @trusted\nfunction f(): number { let n = 0; for (let i = 0; i < 1; i++) { let i = 0; n = n + 1; } return n; }\n";
    let program = lower_source("for.ts", source).expect("source should lower");
    let function = &program.functions[0];
    let outer = function
        .body
        .iter()
        .find_map(|statement| match statement {
            Stmt::Block(statements) => Some(statements),
            _ => None,
        })
        .expect("expected for block");
    let while_body = outer
        .iter()
        .find_map(|statement| match statement {
            Stmt::While { body, .. } => Some(body),
            _ => None,
        })
        .expect("expected while");
    assert!(matches!(while_body.first(), Some(Stmt::Block(_))), "{while_body:?}");
    let continue_source = "// @trusted\nfunction f(): number { for (let i = 0; i < 1; i++) { let i = 0; continue; } return 0; }\n";
    let error = lower_source("for.ts", continue_source)
        .expect_err("continue with a shadowing body declaration should be rejected");
    assert!(error.contains("classic for loops with continue and body declarations"), "{error}");
}

#[test]
fn certificates_bind_program_mode_trusted_contracts_and_root() {
    let source = "// @requires x >= 0\n// @ensures result >= 0\n// @total\nfunction abs(x: number): number { if (x < 0) { return -x; } return x; }\n";
    let program = lower_source("cert.ts", source).expect("source should lower");
    let function = &program.functions[0];
    let certificate =
        certificate_for_function(function, &program, Mode::Strict).expect("certificate");
    let mut changed_program = program.clone();
    changed_program.functions.clear();
    assert!(replay_certificate(function, &changed_program, Mode::Strict, &certificate).is_err());
    assert!(replay_certificate(function, &program, Mode::Gradual, &certificate).is_err());
    let trusted = "// @trusted\n// @ensures result == 1\nfunction g(): number { return 1; }\n// @verified\n// @ensures result == 5\nfunction f(): number { let ignored = g(); return 5; }\n";
    let program = lower_source("trusted.ts", trusted).expect("source should lower");
    let f = program.functions.iter().find(|function| function.name == "f").expect("f");
    let certificate =
        certificate_for_function(f, &program, Mode::Gradual).expect("trusted certificate");
    let mut changed_trusted = program.clone();
    changed_trusted.functions.iter_mut().find(|function| function.name == "g").expect("g").line +=
        1;
    assert!(
        replay_certificate(f, &changed_trusted, Mode::Gradual, &certificate).is_err(),
        "changed trusted contracts must invalidate replay"
    );
}

#[test]
fn bom_is_stripped_consistently_for_annotations() {
    let source =
        "\u{FEFF}// @verified\nfunction f(): number {\n  // @assert false\n  return 1;\n}\n";
    let report = tsrs_proof::verify::verify_source("bom.ts", source, Mode::Gradual)
        .expect("BOM source should check and lower");
    assert_eq!(report.failed_count(), 1, "{:?}", report.functions);
}

#[test]
fn obligation_spans_distinguish_same_line_calls() {
    let source = "// @verified\n// @requires x >= 0\nfunction g(x: number): number { return x; }\n// @verified\nfunction f(): number { let a = g(1); let b = g(2); return a + b; }\n";
    let report = verify_source("spans.ts", source, Mode::Gradual).expect("source should lower");
    let calls: Vec<_> = report.functions[1]
        .obligations
        .iter()
        .filter(|obligation| obligation.name == "call-requires")
        .collect();
    assert_eq!(calls.len(), 2, "{:?}", report.functions[1].obligations);
    assert_eq!(calls[0].line, 5);
    assert_eq!(calls[0].column, 32);
    assert_eq!(calls[1].line, 5);
    assert_eq!(calls[1].column, 46);
    assert_ne!(calls[0].span.start, calls[1].span.start);
}

#[test]
fn obligation_spans_distinguish_same_line_divisions() {
    let source = "// @never_panics\nfunction f(): number {\n  let a = 1 / 2; let b = 3 / 4;\n  return 1;\n}\n";
    let report = verify_source("divisions.ts", source, Mode::Gradual).expect("source should lower");
    let divisions: Vec<_> = report.functions[0]
        .obligations
        .iter()
        .filter(|obligation| obligation.name == "division-by-zero")
        .collect();
    assert_eq!(divisions.len(), 2, "{:?}", report.functions[0].obligations);
    assert_eq!((divisions[0].line, divisions[0].column), (3, 11));
    assert_eq!((divisions[1].line, divisions[1].column), (3, 26));
    assert_ne!(divisions[0].span.start, divisions[1].span.start);
}

#[test]
fn divisions_inside_annotation_formulas_use_annotation_spans() {
    let source = "// @never_panics\nfunction f(): number {\n  // @assert 4 / 2 == 2 && 8 / 4 == 2\n  let i = 0;\n  // @invariant 4 / 2 == 2\n  // @decreases 4 / 2 - i\n  while (i < 1) { i = i + 1; }\n  return 1;\n}\n";
    let report = verify_source("annotation-divisions.ts", source, Mode::Gradual)
        .expect("source should lower");
    let divisions: Vec<_> = report.functions[0]
        .obligations
        .iter()
        .filter(|obligation| obligation.name == "division-by-zero")
        .collect();
    assert!(!divisions.is_empty(), "{:?}", report.functions[0].obligations);
    assert!(divisions.iter().all(|obligation| obligation.line >= 3), "{divisions:?}");
    assert!(
        divisions.iter().any(|obligation| obligation.line == 3 && obligation.column == 16),
        "{divisions:?}"
    );
    assert!(
        divisions.iter().any(|obligation| obligation.line == 3 && obligation.column == 30),
        "{divisions:?}"
    );
    assert!(
        divisions.iter().any(|obligation| obligation.line == 5 && obligation.column == 19),
        "{divisions:?}"
    );
    assert!(
        divisions.iter().any(|obligation| obligation.line == 6 && obligation.column == 19),
        "{divisions:?}"
    );
}

#[test]
fn obligation_spans_track_individual_invariants_and_measures() {
    let source = "// @verified\nfunction f(): number {\n  let i = 0;\n  // @invariant i >= 0\n  // @invariant i == 1\n  // @decreases 1 - i\n  while (i < 1) { i = i + 1; }\n  return i;\n}\n";
    let report =
        verify_source("invariants.ts", source, Mode::Gradual).expect("source should lower");
    let obligations = &report.functions[0].obligations;
    let entries: Vec<_> =
        obligations.iter().filter(|obligation| obligation.name == "loop-entry").collect();
    assert_eq!(entries.len(), 2, "{obligations:?}");
    assert_eq!((entries[0].line, entries[0].column), (4, 6));
    assert_eq!((entries[1].line, entries[1].column), (5, 6));
    let decreases: Vec<_> = obligations
        .iter()
        .filter(|obligation| {
            obligation.name == "loop-measure-nonnegative" || obligation.name == "loop-decreases"
        })
        .collect();
    assert!(!decreases.is_empty(), "{obligations:?}");
    assert!(
        decreases.iter().all(|obligation| obligation.line == 6 && obligation.column == 6),
        "{decreases:?}"
    );
}

#[test]
fn obligation_spans_handle_bom_crlf_and_utf16_columns() {
    let source = "\u{FEFF}// @verified\r\n// @requires x >= 0\r\nfunction g(x: number): number { return x; }\r\n// @verified\r\n// @ensures result == 0\r\nfunction f(): number {\r\n  let s = \"😀\"; let a = g(1);\r\n  return 1;\r\n}\r\n";
    let report = tsrs_proof::verify::verify_source("bom-span.ts", source, Mode::Gradual)
        .expect("BOM/CRLF source should check and lower");
    let function = &report.functions[1];
    let call = function
        .obligations
        .iter()
        .find(|obligation| obligation.name == "call-requires")
        .expect("call obligation");
    assert_eq!((call.line, call.column), (7, 25), "{call:?}");
    let ensures = function
        .obligations
        .iter()
        .find(|obligation| obligation.name == "ensures")
        .expect("ensures obligation");
    assert_eq!((ensures.line, ensures.column), (8, 3), "{ensures:?}");
}

#[test]
fn ensures_obligation_uses_overridden_finally_return_span() {
    let source = "// @verified\n// @ensures result == 1\nfunction f(): number {\n  try {\n    return 1;\n  } finally {\n    return 1;\n  }\n}\n";
    let report =
        verify_source("finally-span.ts", source, Mode::Gradual).expect("source should lower");
    let ensures = report.functions[0]
        .obligations
        .iter()
        .find(|obligation| obligation.name == "ensures")
        .expect("ensures obligation");
    assert_eq!((ensures.line, ensures.column), (7, 5), "{ensures:?}");
}

#[test]
fn certificates_bind_obligation_spans() {
    let source = "// @verified\nfunction f(): number {\n  // @assert true\n  return 1;\n}\n";
    let program = lower_source("cert-span.ts", source).expect("source should lower");
    let function = &program.functions[0];
    let mut certificate =
        certificate_for_function(function, &program, Mode::Gradual).expect("certificate");
    assert!(!certificate.obligations.is_empty());
    certificate.obligations[0].span.column += 1;
    let error = replay_certificate(function, &program, Mode::Gradual, &certificate)
        .expect_err("tampered obligation span must be rejected");
    assert!(error.contains("does not match the regenerated obligation"), "{error}");
}

#[test]
fn adjacent_and_unicode_separated_annotations_are_not_lost() {
    let adjacent = "/** @verified */ /** @ensures false */\nfunction f(): number { return 1; }\n";
    let report = verify_source("adjacent.ts", adjacent, Mode::Gradual)
        .expect("adjacent comment source should lower");
    assert_eq!(report.failed_count(), 1, "{:?}", report.functions);
    let separated =
        "// @verified\nfunction f(): number {\u{2028}// @assert false\n  return 1;\n}\n";
    let report = verify_source("separated.ts", separated, Mode::Gradual)
        .expect("U+2028 separated source should lower");
    assert_eq!(report.failed_count(), 1, "{:?}", report.functions);
    let paragraph =
        "// @verified\nfunction f(): number {\u{2029}// @assert false\n  return 1;\n}\n";
    let report = verify_source("paragraph.ts", paragraph, Mode::Gradual)
        .expect("U+2029 separated source should lower");
    assert_eq!(report.failed_count(), 1, "{:?}", report.functions);
}

#[test]
fn lexical_bindings_are_predeclared_for_tdz() {
    let block = "// @verified\nfunction f(): number { let x = 0; do {\n  // @assert x == 0\n  break; let x = 1; } while (false); return 0; }\n";
    let error = verify_source("tdz.ts", block, Mode::Gradual)
        .expect_err("assertion referencing a later block binding must be rejected");
    assert!(error.contains("used before its declaration"), "{error}");
    let initializer = "// @verified\nfunction f(): number { let y = x; let x = 1; return y; }\n";
    let error = verify_source("tdz-init.ts", initializer, Mode::Gradual)
        .expect_err("initializer referencing a later binding must be rejected");
    assert!(error.contains("used before its declaration"), "{error}");
    let assignment =
        "// @verified\nfunction f(): number { let x = 0; { x = 1; let x = 2; } return x; }\n";
    let error = verify_source("tdz-assign.ts", assignment, Mode::Gradual)
        .expect_err("assignment before a later binding must be rejected");
    assert!(error.contains("used before its declaration"), "{error}");
}

#[test]
fn classic_for_continue_with_switch_is_supported() {
    let source = "// @verified\nfunction f(): number { for (let i = 0; i < 2; i++) { switch (i) { case 0: continue; } } return 1; }\n";
    let report = verify_source("for-switch.ts", source, Mode::Gradual)
        .expect("for loop with switch continue should lower");
    assert!(!report.has_failures(), "{}", format_report(&report));
}

#[test]
fn clause_provenance_is_recorded_separately_from_primary_span() {
    let source = "// @verified\n// @requires x >= 0\n// @requires x <= 10\n// @ensures result == x + 1\n// @ensures result >= 1\nfunction g(x: number): number { return x + 1; }\n// @verified\nfunction f(): number { return g(2); }\n";
    let report = verify_source("clauses.ts", source, Mode::Gradual).expect("source should lower");
    let g = &report.functions[0];
    assert!(
        !g.obligations.iter().any(|obligation| obligation.name == "call-requires"),
        "requires are checked at call sites"
    );
    let f = &report.functions[1];
    let calls: Vec<_> =
        f.obligations.iter().filter(|obligation| obligation.name == "call-requires").collect();
    assert_eq!(calls.len(), 2, "{:?}", f.obligations);
    assert_eq!(calls[0].line, calls[1].line);
    assert_eq!(calls[0].column, calls[1].column);
    let clauses: Vec<_> = calls.iter().map(|obligation| obligation.clause_span).collect();
    assert!(clauses[0].is_some() && clauses[1].is_some(), "{clauses:?}");
    assert_ne!(clauses[0], clauses[1], "{clauses:?}");
    let ensures: Vec<_> =
        g.obligations.iter().filter(|obligation| obligation.name == "ensures").collect();
    assert_eq!(ensures.len(), 2, "{:?}", g.obligations);
    assert_eq!(ensures[0].line, ensures[1].line);
    assert_eq!(ensures[0].column, ensures[1].column);
    let ensures_clauses: Vec<_> = ensures.iter().map(|obligation| obligation.clause_span).collect();
    assert!(ensures_clauses[0].is_some() && ensures_clauses[1].is_some(), "{ensures_clauses:?}");
    assert_ne!(ensures_clauses[0], ensures_clauses[1], "{ensures_clauses:?}");
}

#[test]
fn raw_lowering_matches_checked_lowering_with_bom() {
    let source = "// @verified\n// @ensures result == 1\nfunction f(): number { return 1; }\n";
    let plain = lower_source("bom.ts", source).expect("plain lowering");
    let with_bom = lower_source("bom.ts", &format!("\u{FEFF}{source}")).expect("BOM lowering");
    assert_eq!(plain, with_bom);
    let checked =
        tsrs_proof::verify::verify_source("bom.ts", &format!("\u{FEFF}{source}"), Mode::Gradual)
            .expect("checked BOM source");
    assert!(!checked.has_failures(), "{}", format_report(&checked));
}

#[test]
fn proof_diagnostics_do_not_duplicate_failed_obligations() {
    let (_, report) = verify_source_diagnostics(
        "duplicate.ts",
        "// @ensures result == 0\nfunction f(): number { return 1; }\n",
        Mode::Gradual,
    )
    .expect("source should verify to a report");
    let diagnostics = proof_diagnostics(&report);
    let ensures_failures = diagnostics
        .iter()
        .filter(|diagnostic| diagnostic.message.contains("ensures obligation failed"))
        .count();
    assert_eq!(ensures_failures, 1, "{diagnostics:?}");
    let duplicated_errors = diagnostics
        .iter()
        .filter(|diagnostic| diagnostic.message.contains("ensures: no proof found"))
        .count();
    assert_eq!(duplicated_errors, 0, "{diagnostics:?}");
}

#[test]
fn lowering_temporaries_avoid_parameter_names() {
    let mut offset = 0usize;
    for _ in 0..16 {
        let source = format!(
            "// @verified\nfunction f(__tsrs_switch_{offset}: number): number {{ switch (0) {{ default: return __tsrs_switch_{offset}; }} }}\n"
        );
        let found = source.find(" switch (").expect("switch statement") + 1;
        if found == offset {
            let report = verify_source("switch-collision.ts", &source, Mode::Gradual)
                .expect("colliding parameter name should lower");
            assert!(!report.has_failures(), "{}", format_report(&report));
            return;
        }
        offset = found;
    }
    panic!("switch offset did not converge");
}

#[test]
fn certificates_persist_and_replay_from_json() {
    let source = "// @verified\n// @ensures result == 1\nfunction g(): number { return 1; }\n// @verified\n// @ensures result == 1\nfunction f(): number { return g(); }\n";
    let program =
        tsrs_proof::verify::verify_source_with_program("persist.ts", source, Mode::Gradual)
            .expect("source should check")
            .0;
    let g = program.functions.iter().find(|function| function.name == "g").expect("g");
    let f = program.functions.iter().find(|function| function.name == "f").expect("f");
    let f_certificate = certificate_for_function(f, &program, Mode::Gradual)
        .expect("f certificate should be issued");
    let g_certificate =
        certificate_for_function(g, &program, Mode::Gradual).expect("g certificate");
    let json = f_certificate.to_json().expect("certificate should serialize");
    let parsed = FunctionCertificate::from_json(&json).expect("certificate should parse");
    assert_eq!(parsed.function, "f");
    assert_eq!(parsed.mode, Mode::Gradual);
    assert_eq!(parsed.dependencies.len(), 1);
    replay_certificate(f, &program, Mode::Gradual, &parsed)
        .expect("persisted certificate should replay");
    let mut tampered = parsed;
    tampered.function_ir.line += 1;
    assert!(
        replay_certificate(f, &program, Mode::Gradual, &tampered).is_err(),
        "tampered persisted IR must fail replay"
    );
    let list = certificates_to_json(&[g_certificate, f_certificate]).expect("list serialize");
    let parsed_list = certificates_from_json(&list).expect("list parse");
    assert_eq!(parsed_list.len(), 2);
    replay_certificate(g, &program, Mode::Gradual, &parsed_list[0])
        .expect("first list certificate should replay");
    replay_certificate(f, &program, Mode::Gradual, &parsed_list[1])
        .expect("second list certificate should replay");
    let error = FunctionCertificate::from_json("{not json").expect_err("malformed JSON must fail");
    assert!(error.contains("cannot parse certificate"), "{error}");
}

#[test]
fn program_certificate_deduplicates_shared_dependencies() {
    let source = "// @verified\n// @ensures result == 1\nfunction c(): number { return 1; }\n// @verified\n// @ensures result == 1\nfunction b(): number { return c(); }\n// @verified\n// @ensures result == 1\nfunction a(): number { return b() + c() - c(); }\n";
    let program = tsrs_proof::verify::verify_source_with_program("dedup.ts", source, Mode::Gradual)
        .expect("source should verify")
        .0;
    let a = program.functions.iter().find(|function| function.name == "a").expect("a");
    let certificate = certificate_for_function(a, &program, Mode::Gradual).expect("certificate");
    assert_eq!(certificate.dependencies.len(), 2, "tree has direct b and c");
    let program_certificate = ProgramCertificate::from_certificates(vec![certificate]);
    let names: Vec<_> = program_certificate
        .functions
        .iter()
        .map(|certificate| certificate.function.as_str())
        .collect();
    assert_eq!(names, ["a", "b", "c"]);
    let json = program_certificate.to_json().expect("program certificate serialize");
    assert_eq!(json.matches("\"function\":\"c\"").count(), 1, "{json}");
    let parsed = ProgramCertificate::from_json(&json).expect("program certificate parse");
    parsed.replay_all(&program, Mode::Gradual).expect("deduplicated certificate should replay");
    let mut tampered = parsed;
    let c = tampered
        .functions
        .iter_mut()
        .find(|certificate| certificate.function == "c")
        .expect("c certificate");
    c.function_ir.line += 1;
    let error = tampered.replay_all(&program, Mode::Gradual).expect_err("tampered c must fail");
    assert!(error.contains("stale function IR"), "{error}");
    let mut missing = ProgramCertificate::from_json(&json).expect("parse again");
    missing.functions.retain(|certificate| certificate.function != "c");
    let error = missing.replay_all(&program, Mode::Gradual).expect_err("missing c must fail");
    assert!(error.contains("missing certificate for dependency c"), "{error}");
}

#[test]
fn project_reports_and_diagnostics_carry_module_provenance() {
    let files = [
        ProjectFile {
            path: "lib.ts".to_owned(),
            source: "// @verified\n// @ensures result == x + x\nexport function double(x: number): number { return x + x; }\n".to_owned(),
        },
        ProjectFile {
            path: "entry.ts".to_owned(),
            source: "import { double as twice } from \"./lib\";\n// @verified\n// @ensures result == 5\nexport function main(): number { return twice(2); }\n".to_owned(),
        },
    ];
    let report =
        verify_project(&files, "entry.ts", Mode::Gradual, &ProofCompilerOptions::default())
            .expect("project should compile");
    let double =
        report.functions.iter().find(|function| function.name == "double").expect("double");
    let main = report.functions.iter().find(|function| function.name == "main").expect("main");
    assert_eq!(double.module_path.as_deref(), Some("lib.ts"));
    assert_eq!(double.source_name.as_deref(), Some("double"));
    assert_eq!(main.module_path.as_deref(), Some("entry.ts"));
    assert_eq!(main.source_name.as_deref(), Some("main"));
    assert_eq!(main.span.line, 4);
    let double_hash = double.source_hash.as_deref().expect("lib hash");
    let main_hash = main.source_hash.as_deref().expect("entry hash");
    assert_eq!(double_hash.len(), 64);
    assert_eq!(main_hash.len(), 64);
    assert_ne!(double_hash, main_hash);
    assert!(double_hash.bytes().all(|byte| byte.is_ascii_hexdigit()));
    assert_eq!(main.status, FunctionStatus::Failed);
    let report_text = format_report(&report);
    assert!(report_text.contains("lib.ts:double: Verified"), "{report_text}");
    assert!(report_text.contains("entry.ts:main: Failed"), "{report_text}");
    assert!(report_text.contains("entry.ts:4:"), "{report_text}");
    let diagnostics = proof_diagnostics(&report);
    assert_ne!(diagnostics.len(), 0);
    assert!(
        diagnostics.iter().any(|diagnostic| diagnostic.message.contains("entry.ts:4:")),
        "{diagnostics:?}"
    );
    assert!(
        diagnostics.iter().all(|diagnostic| diagnostic.kind != DiagnosticKind::Proof
            || diagnostic.message.starts_with("entry.ts:")),
        "{diagnostics:?}"
    );
}

fn strip_provenance(value: &mut serde_json::Value) {
    match value {
        serde_json::Value::Object(map) => {
            map.remove("module_path");
            map.remove("source_name");
            map.remove("source_hash");
            map.remove("clause_module_path");
            for child in map.values_mut() {
                strip_provenance(child);
            }
        }
        serde_json::Value::Array(items) => {
            for child in items {
                strip_provenance(child);
            }
        }
        _ => {}
    }
}

fn strip_json_provenance(json: &str) -> String {
    let mut value: serde_json::Value = serde_json::from_str(json).expect("valid certificate json");
    strip_provenance(&mut value);
    serde_json::to_string(&value).expect("re-serialize certificate json")
}

#[test]
fn certificates_bind_module_provenance_and_replay_legacy_json() {
    let files = [
        ProjectFile {
            path: "lib.ts".to_owned(),
            source: "// @trusted\n// @ensures result == x\nexport function id(x: number): number { return x; }\n".to_owned(),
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
    .expect("project should verify");
    let main = program.functions.iter().find(|function| function.name == "main").expect("main");
    let certificate = certificate_for_function(main, &program, Mode::Gradual).expect("certificate");
    assert_eq!(certificate.function_ir.module_path.as_deref(), Some("entry.ts"));
    assert_eq!(certificate.function_ir.source_name.as_deref(), Some("main"));
    assert_eq!(certificate.function_ir.source_hash, main.source_hash);
    assert_eq!(certificate.trusted_function_irs.len(), 1);
    assert_eq!(certificate.trusted_function_irs[0].module_path.as_deref(), Some("lib.ts"));
    replay_certificate(main, &program, Mode::Gradual, &certificate).expect("certificate replay");

    let legacy_json = strip_json_provenance(&certificate.to_json().expect("serialize certificate"));
    let legacy = FunctionCertificate::from_json(&legacy_json).expect("legacy certificate parse");
    assert_eq!(legacy.function_ir.module_path, None);
    assert_eq!(legacy.function_ir.source_hash, None);
    replay_certificate(main, &program, Mode::Gradual, &legacy).expect("legacy certificate replay");

    let legacy_list_json = strip_json_provenance(
        &certificates_to_json(std::slice::from_ref(&certificate)).expect("serialize list"),
    );
    let legacy_list = certificates_from_json(&legacy_list_json).expect("legacy list parse");
    replay_certificate(main, &program, Mode::Gradual, &legacy_list[0])
        .expect("legacy list certificate replay");

    let flat = ProgramCertificate::from_certificates(vec![certificate.clone()]);
    let legacy_flat_json = strip_json_provenance(&flat.to_json().expect("serialize flat"));
    let legacy_flat = ProgramCertificate::from_json(&legacy_flat_json).expect("legacy flat parse");
    legacy_flat.replay_all(&program, Mode::Gradual).expect("legacy flat replay");

    let mut wrong_module = certificate.clone();
    wrong_module.function_ir.module_path = Some("elsewhere.ts".to_owned());
    let error = replay_certificate(main, &program, Mode::Gradual, &wrong_module)
        .expect_err("wrong module path must fail");
    assert!(error.contains("module path of certificate"), "{error}");
    let mut wrong_source = certificate.clone();
    wrong_source.function_ir.source_name = Some("renamed".to_owned());
    let error = replay_certificate(main, &program, Mode::Gradual, &wrong_source)
        .expect_err("wrong source name must fail");
    assert!(error.contains("source name of certificate"), "{error}");
    let mut wrong_hash = certificate.clone();
    wrong_hash.function_ir.source_hash = Some("0".repeat(64));
    let error = replay_certificate(main, &program, Mode::Gradual, &wrong_hash)
        .expect_err("wrong source hash must fail");
    assert!(error.contains("source hash of certificate"), "{error}");

    let changed_entry = [
        ProjectFile { path: "lib.ts".to_owned(), source: files[0].source.clone() },
        ProjectFile {
            path: "entry.ts".to_owned(),
            source: format!("{}\n// trailing comment\n", files[1].source.trim_end()),
        },
    ];
    let (changed_program, _) = verify_project_with_program(
        &changed_entry,
        "entry.ts",
        Mode::Gradual,
        &ProofCompilerOptions::default(),
    )
    .expect("changed project should verify");
    let changed_main =
        changed_program.functions.iter().find(|function| function.name == "main").expect("main");
    let error = replay_certificate(changed_main, &changed_program, Mode::Gradual, &certificate)
        .expect_err("changed source hash must fail replay");
    assert!(error.contains("source hash of certificate"), "{error}");

    let changed_lib = [
        ProjectFile {
            path: "lib.ts".to_owned(),
            source: format!("{}\n// trailing trusted comment\n", files[0].source.trim_end()),
        },
        ProjectFile { path: "entry.ts".to_owned(), source: files[1].source.clone() },
    ];
    let (changed_lib_program, _) = verify_project_with_program(
        &changed_lib,
        "entry.ts",
        Mode::Gradual,
        &ProofCompilerOptions::default(),
    )
    .expect("changed lib project should verify");
    let changed_lib_main = changed_lib_program
        .functions
        .iter()
        .find(|function| function.name == "main")
        .expect("main");
    let error =
        replay_certificate(changed_lib_main, &changed_lib_program, Mode::Gradual, &certificate)
            .expect_err("changed trusted source hash must fail replay");
    assert!(error.contains("source hash of certificate"), "{error}");
}

#[test]
fn call_requires_clause_owner_carries_callee_module_and_replays() {
    let failing_files = [
        ProjectFile {
            path: "lib.ts".to_owned(),
            source: "// @verified\n// @requires x > 0\n// @ensures result == x\nexport function check(x: number): number { return x; }\n".to_owned(),
        },
        ProjectFile {
            path: "entry.ts".to_owned(),
            source: "import { check } from \"./lib\";\n// @verified\n// @ensures result == 0\nexport function main(): number { return check(0); }\n".to_owned(),
        },
    ];
    let report =
        verify_project(&failing_files, "entry.ts", Mode::Gradual, &ProofCompilerOptions::default())
            .expect("failing project should still produce a report");
    let main = report.functions.iter().find(|function| function.name == "main").expect("main");
    let call_requires = main
        .obligations
        .iter()
        .find(|obligation| obligation.name == "call-requires")
        .expect("call-requires obligation");
    assert!(!call_requires.proved);
    assert_eq!(call_requires.clause_module_path.as_deref(), Some("lib.ts"));
    let clause_span = call_requires.clause_span.expect("clause span");
    assert_eq!(clause_span.line, 2);
    let report_text = format_report(&report);
    assert!(report_text.contains("entry.ts:3:"), "{report_text}");
    assert!(report_text.contains("clause at lib.ts:2:"), "{report_text}");
    let diagnostics = proof_diagnostics(&report);
    assert!(
        diagnostics.iter().any(|diagnostic| diagnostic.message.contains("clause at lib.ts:2:")),
        "{diagnostics:?}"
    );

    let verified_files = [
        ProjectFile {
            path: "lib.ts".to_owned(),
            source: "// @verified\n// @requires x > 0\n// @ensures result == x\nexport function check(x: number): number { return x; }\n".to_owned(),
        },
        ProjectFile {
            path: "entry.ts".to_owned(),
            source: "import { check } from \"./lib\";\n// @verified\n// @ensures result == 1\nexport function main(): number { return check(1); }\n".to_owned(),
        },
    ];
    let (program, project_report) = verify_project_with_program(
        &verified_files,
        "entry.ts",
        Mode::Gradual,
        &ProofCompilerOptions::default(),
    )
    .expect("verified project should compile");
    assert!(!project_report.has_failures());
    let verified_main =
        program.functions.iter().find(|function| function.name == "main").expect("main");
    let certificate = certificate_for_function(verified_main, &program, Mode::Gradual)
        .expect("verified certificate");
    let obligation = certificate
        .obligations
        .iter()
        .find(|obligation| obligation.name == "call-requires")
        .expect("certificate call-requires");
    assert_eq!(obligation.clause_module_path.as_deref(), Some("lib.ts"));
    replay_certificate(verified_main, &program, Mode::Gradual, &certificate)
        .expect("certificate with clause owner should replay");

    let legacy_json = strip_json_provenance(&certificate.to_json().expect("serialize certificate"));
    let legacy = FunctionCertificate::from_json(&legacy_json).expect("legacy parse");
    replay_certificate(verified_main, &program, Mode::Gradual, &legacy)
        .expect("legacy certificate without clause owner should replay");

    let mut tampered = certificate.clone();
    let tampered_obligation = tampered
        .obligations
        .iter_mut()
        .find(|obligation| obligation.name == "call-requires")
        .expect("call-requires");
    tampered_obligation.clause_module_path = Some("entry.ts".to_owned());
    let error = replay_certificate(verified_main, &program, Mode::Gradual, &tampered)
        .expect_err("wrong clause module owner must fail replay");
    assert!(error.contains("clause module path"), "{error}");
}

#[test]
fn recursive_function_with_function_decreases_verifies_and_replays() {
    let source = "// @requires n >= 0\n// @ensures result >= 0\n// @decreases n\nfunction sum(n: number): number {\n  if (n < 1) { return 0; }\n  return n + sum(n - 1);\n}\n";
    let report = verify_source("recursive.ts", source, Mode::Gradual)
        .expect("recursive source with decreases should lower");
    assert_eq!(report.failed_count(), 0, "{}", format_report(&report));
    let sum = report.functions.iter().find(|function| function.name == "sum").expect("sum");
    assert_eq!(sum.status, FunctionStatus::Verified, "{:?}", sum.errors);
    assert!(sum.obligations.iter().any(|obligation| obligation.name == "call-decreases"));
    assert!(
        sum.obligations
            .iter()
            .filter(|obligation| obligation.name.starts_with("call-decreases"))
            .all(|obligation| obligation.proved)
    );
    let program = lower_source("recursive.ts", source).expect("source lowers");
    let function = program.functions.iter().find(|function| function.name == "sum").expect("sum");
    let certificate =
        certificate_for_function(function, &program, Mode::Gradual).expect("recursive certificate");
    assert!(certificate.dependencies.is_empty());
    replay_certificate(function, &program, Mode::Gradual, &certificate)
        .expect("recursive certificate should replay");
}

#[test]
fn recursive_function_without_decreasing_call_fails_termination() {
    let source = "// @requires n >= 0\n// @ensures result >= 0\n// @decreases n\nfunction bad(n: number): number {\n  if (n < 1) { return 0; }\n  return bad(n);\n}\n";
    let report = verify_source("recursive.ts", source, Mode::Gradual)
        .expect("recursive source should lower");
    assert_eq!(report.failed_count(), 1, "{}", format_report(&report));
    let bad = report.functions.iter().find(|function| function.name == "bad").expect("bad");
    assert!(
        bad.obligations
            .iter()
            .any(|obligation| { obligation.name == "call-decreases" && !obligation.proved }),
        "{:?}",
        bad.obligations
    );
}

#[test]
fn mutually_recursive_functions_with_measures_verify() {
    let source = "// @requires n >= 0\n// @ensures result >= 0\n// @decreases n\nfunction f(n: number): number {\n  if (n < 1) { return 0; }\n  return g(n - 1);\n}\n// @requires n >= 0\n// @ensures result >= 0\n// @decreases n\nfunction g(n: number): number {\n  if (n < 1) { return 0; }\n  return f(n - 1);\n}\n";
    let report = verify_source("mutual.ts", source, Mode::Gradual)
        .expect("mutual recursive source should lower");
    assert_eq!(report.failed_count(), 0, "{}", format_report(&report));
    for function in &report.functions {
        assert_eq!(
            function.status,
            FunctionStatus::Verified,
            "{}: {:?}",
            function.name,
            function.errors
        );
    }
    let program = lower_source("mutual.ts", source).expect("source lowers");
    let mut certificates = Vec::new();
    for name in ["f", "g"] {
        let function =
            program.functions.iter().find(|function| function.name == name).expect("function");
        let certificate = certificate_for_function(function, &program, Mode::Gradual)
            .expect("mutual certificate");
        assert!(certificate.dependencies.is_empty());
        assert!(
            replay_certificate(function, &program, Mode::Gradual, &certificate).is_err(),
            "nested certificate replay must reject mutual recursion"
        );
        certificates.push(certificate);
    }
    let flat = ProgramCertificate::from_certificates(certificates.clone());
    flat.replay_all(&program, Mode::Gradual).expect("mutual program certificate should replay");
    let mut missing = flat;
    missing.functions.retain(|certificate| certificate.function == "f");
    let error = missing.replay_all(&program, Mode::Gradual).expect_err("missing SCC member");
    assert!(error.contains("recursive dependency"), "{error}");
}

#[test]
fn recursive_counterexamples_are_rejected() {
    let mutated = "// @requires n >= 0\n// @decreases n\nfunction bad(n: number): number {\n  n = n + 1;\n  return bad(n - 1);\n}\n";
    let report = verify_source("mutated.ts", mutated, Mode::Gradual)
        .expect("mutated recursive source lowers");
    let bad = report.functions.iter().find(|function| function.name == "bad").expect("bad");
    assert_eq!(bad.status, FunctionStatus::Failed);
    assert!(
        bad.obligations
            .iter()
            .any(|obligation| { obligation.name == "call-decreases" && !obligation.proved }),
        "{:?}",
        bad.obligations
    );

    let fractional = "// @requires n >= 0\n// @decreases n\nfunction bad(n: number): number {\n  if (n <= 0) { return 0; }\n  return bad(n - 1);\n}\n";
    let report = verify_source("fractional.ts", fractional, Mode::Gradual)
        .expect("fractional recursive source lowers");
    let bad = report.functions.iter().find(|function| function.name == "bad").expect("bad");
    assert_eq!(bad.status, FunctionStatus::Failed);
    assert!(
        bad.obligations.iter().any(|obligation| {
            obligation.name == "call-decreases-nonnegative" && !obligation.proved
        }),
        "{:?}",
        bad.obligations
    );

    let negative_entry = "// @requires n >= -10\n// @decreases n\nfunction bad(n: number): number {\n  if (n < 1) { return 0; }\n  return bad(n - 1);\n}\n";
    let report = verify_source("negative.ts", negative_entry, Mode::Gradual)
        .expect("negative measure source lowers");
    let bad = report.functions.iter().find(|function| function.name == "bad").expect("bad");
    assert_eq!(bad.status, FunctionStatus::Failed);
    assert!(
        bad.obligations.iter().any(|obligation| {
            obligation.name == "function-measure-nonnegative" && !obligation.proved
        }),
        "{:?}",
        bad.obligations
    );

    let async_recursive = "// @verified\n// @decreases n\nasync function bad(n: number): Promise<number> {\n  if (n < 1) { return 0; }\n  return await bad(n - 1);\n}\n";
    let error = verify_source("async-recursive.ts", async_recursive, Mode::Gradual)
        .expect_err("async recursive source should be rejected");
    assert!(error.contains("async recursive function"), "{error}");
}

#[test]
fn switch_case_lexical_declarations_and_literal_string_indexing() {
    let switch_source = "// @verified\n// @ensures result == 2\nfunction f(x: number): number {\n  switch (x) {\n    case 1: {\n      let y = 2;\n      return y;\n    }\n    default: {\n      let z = 2;\n      return z;\n    }\n  }\n}\n";
    let report = verify_source("switch.ts", switch_source, Mode::Gradual)
        .expect("switch source should lower");
    assert!(!report.has_failures(), "{}", tsrs_proof::verify::format_report(&report));

    let bare_case_source = "// @verified\n// @ensures result == 2\nfunction f(x: number): number {\n  switch (x) {\n    case 1:\n      let y = 2;\n      return y;\n    default:\n      return 2;\n  }\n}\n";
    let report = verify_source("switch-bare.ts", bare_case_source, Mode::Gradual)
        .expect("switch source with lexical declaration should lower");
    assert!(!report.has_failures(), "{}", tsrs_proof::verify::format_report(&report));

    let index_source = "// @verified\n// @ensures result == 1\nfunction f(): number {\n  return \"abc\"[1] == \"b\" ? 1 : 0;\n}\n";
    let report = verify_source("literal-index.ts", index_source, Mode::Gradual)
        .expect("literal string indexing should lower");
    assert!(!report.has_failures(), "{}", tsrs_proof::verify::format_report(&report));
}

#[test]
fn nested_and_argument_conditional_expressions_verify() {
    let source = "// @verified\n// @requires n >= 0\n// @ensures result >= 1\nfunction choose(n: number): number {\n  let x = n >= 0 ? (n == 0 ? 1 : 2) : 3;\n  return x;\n}\n";
    let report = verify_source("ite.ts", source, Mode::Gradual)
        .expect("conditional expression source should lower");
    assert!(!report.has_failures(), "{}", tsrs_proof::verify::format_report(&report));

    let arg_source = "// @requires x >= 1\n// @ensures result >= 1\nfunction helper(x: number): number { return x; }\n// @verified\n// @requires n >= 0\n// @ensures result >= 1\nfunction caller(n: number): number {\n  return helper(n > 0 ? 1 : 2);\n}\n";
    let report = verify_source("ite-arg.ts", arg_source, Mode::Gradual)
        .expect("conditional argument source should lower");
    assert!(!report.has_failures(), "{}", tsrs_proof::verify::format_report(&report));
}

#[test]
fn boolean_arrays_snapshot_assignment_length_and_iteration() {
    let first = "// @verified\n// @ensures result == old(flag)\nfunction first(flag: boolean): boolean {\n  let values: boolean[] = [flag, false];\n  flag = false;\n  return values[0];\n}\n";
    let report = verify_source("bool-array.ts", first, Mode::Gradual).expect("source should lower");
    assert!(!report.has_failures(), "{:?}", report.functions[0].errors);

    let assignment = "// @verified\n// @ensures result == flag\nfunction f(flag: boolean): boolean {\n  let a: boolean[] = [true, false];\n  a[1] = flag;\n  a[0] = flag ? true : false;\n  return a[1];\n}\n";
    let report = verify_source("bool-array-assign.ts", assignment, Mode::Gradual)
        .expect("source should lower");
    assert!(!report.has_failures(), "{:?}", report.functions[0].errors);

    let length = "// @verified\n// @ensures result == 2\nfunction f(): number {\n  let a: boolean[] = [true, false];\n  return a.length;\n}\n";
    let report =
        verify_source("bool-array-length.ts", length, Mode::Gradual).expect("source should lower");
    assert!(!report.has_failures(), "{:?}", report.functions[0].errors);

    let iteration = "// @verified\n// @ensures result == 1\nfunction f(): number {\n  let count = 0;\n  for (const v of [true, false]) {\n    if (!v) { continue; }\n    count = count + 1;\n  }\n  return count;\n}\n";
    let report = verify_source("bool-array-forof.ts", iteration, Mode::Gradual)
        .expect("source should lower");
    assert!(!report.has_failures(), "{:?}", report.functions[0].errors);

    let variable_iteration = "// @verified\n// @ensures result == 1\nfunction f(): number {\n  let a: boolean[] = [true, false];\n  let count = 0;\n  for (const v of a) {\n    if (v) { count = count + 1; }\n    if (!v) { break; }\n  }\n  return count;\n}\n";
    let report = verify_source("bool-array-forof-var.ts", variable_iteration, Mode::Gradual)
        .expect("source should lower");
    assert!(!report.has_failures(), "{:?}", report.functions[0].errors);

    let async_iteration = "// @verified\n// @ensures result == 1\nasync function f(): Promise<number> {\n  let a: boolean[] = [true];\n  for await (const v of a) {\n    if (v) { return 1; }\n  }\n  return 0;\n}\n";
    let report = verify_source("bool-array-forawait.ts", async_iteration, Mode::Gradual)
        .expect("source should lower");
    assert!(!report.has_failures(), "{:?}", report.functions[0].errors);
}

#[test]
fn boolean_arrays_reject_mixed_elements_and_out_of_bounds_access() {
    let mixed = "// @verified\nfunction f(): number { let a = [true, 1]; return 0; }\n";
    let error = verify_source("mixed.ts", mixed, Mode::Gradual)
        .expect_err("mixed array should be rejected");
    assert!(error.contains("array elements"), "{error}");

    let out_of_bounds =
        "// @verified\nfunction f(): number { let a: boolean[] = [true]; return a[1] ? 1 : 0; }\n";
    let report =
        verify_source("bounds.ts", out_of_bounds, Mode::Gradual).expect("source should lower");
    assert!(
        report.functions[0]
            .errors
            .iter()
            .any(|error| error.contains("boolean array index 1 out of bounds")),
        "{:?}",
        report.functions[0].errors
    );
}

#[test]
fn scalar_throw_payloads_flow_through_finally_and_catch() {
    let preserved = "// @verified\n// @ensures result == old(x)\nfunction f(x: number): number {\n  try {\n    try {\n      throw x;\n    } finally {\n      x = 0;\n    }\n  } catch (e: any) {\n    return e;\n  }\n}\n";
    let report =
        verify_source("throw-payload.ts", preserved, Mode::Gradual).expect("source should lower");
    assert!(!report.has_failures(), "{:?}", report.functions[0].errors);

    let false_claim = "// @verified\n// @ensures result == 0\nfunction f(x: number): number {\n  try {\n    try {\n      throw x;\n    } finally {\n      x = 0;\n    }\n  } catch (e: any) {\n    return e;\n  }\n}\n";
    let report =
        verify_source("throw-false.ts", false_claim, Mode::Gradual).expect("source should lower");
    assert!(report.has_failures(), "{:?}", report.functions[0].errors);

    let boolean_payload = "// @verified\n// @ensures result == flag\nfunction f(flag: boolean): boolean {\n  try { throw flag; } catch (e: any) { return e; }\n}\n";
    let report = verify_source("throw-bool.ts", boolean_payload, Mode::Gradual)
        .expect("source should lower");
    assert!(!report.has_failures(), "{:?}", report.functions[0].errors);

    let replacement = "// @verified\n// @ensures result == 1\nfunction f(): number {\n  try {\n    try { throw 0; } finally { throw 1; }\n  } catch (e: any) { return e; }\n}\n";
    let report =
        verify_source("throw-finally.ts", replacement, Mode::Gradual).expect("source should lower");
    assert!(!report.has_failures(), "{:?}", report.functions[0].errors);

    let override_return = "// @verified\n// @ensures result == 1\nfunction f(): number {\n  try { return 0; } finally { return 1; }\n}\n";
    let report = verify_source("throw-override.ts", override_return, Mode::Gradual)
        .expect("source should lower");
    assert!(!report.has_failures(), "{:?}", report.functions[0].errors);
}

#[test]
fn literal_default_parameters_expand_calls_and_emit_defaults() {
    let source = "// @verified\n// @ensures result == old(x)\nfunction identity(x: number = 2): number { return x; }\n// @verified\n// @ensures result == 2\nfunction omitted(): number { return identity(); }\n// @verified\n// @ensures result == 0\nfunction explicit(): number { return identity(0); }\n// @verified\n// @ensures result == flag\nfunction booleanDefault(flag: boolean = true): boolean { return flag; }\n// @verified\nfunction stringDefault(label: string = \"hello\"): string { return label; }\n// @verified\n// @ensures result == 1\nfunction defaultsAtCallSite(): number { return booleanDefault() ? 1 : 0; }\n";
    let report = verify_source("defaults.ts", source, Mode::Gradual).expect("source should lower");
    assert!(!report.has_failures(), "{:?}", report.functions);

    let failing = "// @trusted\n// @requires x > 0\n// @ensures result == x\nfunction positive(x: number = 0): number { return x; }\n// @ensures result == 1\nfunction caller(): number { return positive(); }\n";
    let report =
        verify_source("defaults-pre.ts", failing, Mode::Gradual).expect("source should lower");
    assert!(report.has_failures(), "{:?}", report.functions);
    assert!(
        report.functions.iter().any(|function| {
            function.obligations.iter().any(|obligation| !obligation.proved)
                || function
                    .errors
                    .iter()
                    .any(|error| error.contains("precondition") || error.contains("requires"))
        }),
        "{:?}",
        report.functions
    );

    let required_after = verify_source(
        "params.ts",
        "function f(x: number = 1, y: number): number { return y; }",
        Mode::Gradual,
    )
    .expect_err("required parameter after default should be rejected");
    assert!(required_after.contains("after a default parameter"), "{required_after}");

    let non_literal = verify_source(
        "params.ts",
        "// @trusted\nfunction g(): number { return 1; }\nfunction f(x: number = g()): number { return x; }",
        Mode::Gradual,
    )
    .expect_err("call default should be rejected");
    assert!(non_literal.contains("numeric default parameter"), "{non_literal}");
}

#[test]
fn local_array_destructuring_binds_scalars_and_checks_bounds() {
    let numeric = "// @verified\n// @ensures result == 3\nfunction f(): number { const [a, b] = [1, 2]; return a + b; }\n// @verified\n// @ensures result == 3\nfunction g(): number { let arr = [1, 2, 3]; const [a, b] = arr; return a + b; }\n// @verified\n// @ensures result == 1\nfunction snapshot(): number { let arr = [1, 2]; const [a, b] = arr; arr[0] = 9; return a; }\n";
    let report = verify_source("destructure-number.ts", numeric, Mode::Gradual)
        .expect("numeric array destructuring should lower");
    assert!(!report.has_failures(), "{:?}", report.functions);

    let strings = "// @verified\nfunction f(): number { let s = \"abc\"; const [a, b] = [s.toUpperCase(), \"x\"]; return a.length + b.length; }\n";
    let report = verify_source("destructure-string.ts", strings, Mode::Gradual)
        .expect("string array destructuring should lower");
    assert!(!report.has_failures(), "{:?}", report.functions);

    let booleans = "// @verified\n// @ensures result == 1\nfunction f(): number { let flags: boolean[] = [true, false]; const [a, b] = flags; return a ? 1 : 0; }\n";
    let report = verify_source("destructure-boolean.ts", booleans, Mode::Gradual)
        .expect("boolean array destructuring should lower");
    assert!(!report.has_failures(), "{:?}", report.functions);

    let out_of_bounds =
        "// @verified\nfunction f(): number { let arr = [1]; const [a, b] = arr; return b; }\n";
    let report = verify_source("destructure-bounds.ts", out_of_bounds, Mode::Gradual)
        .expect("out-of-bounds destructuring should lower");
    assert!(report.has_failures(), "{:?}", report.functions);

    let too_long = "// @verified\nfunction f(): number { const [a, b] = [1]; return b; }\n";
    let error = verify_source("destructure-long.ts", too_long, Mode::Gradual)
        .expect_err("literal pattern longer than initializer should be rejected");
    assert!(error.contains("more elements than the array literal"), "{error}");

    let defaults = "// @verified\nfunction f(): number { const [a = 1] = [2]; return a; }\n";
    let error = verify_source("destructure-default.ts", defaults, Mode::Gradual)
        .expect_err("destructuring defaults should be rejected");
    assert!(error.contains("defaults in array destructuring"), "{error}");

    let rest = "// @verified\nfunction f(): number { const [a, ...rest] = [1, 2]; return a; }\n";
    let error = verify_source("destructure-rest.ts", rest, Mode::Gradual)
        .expect_err("destructuring rest should be rejected");
    assert!(error.contains("rest elements in array destructuring"), "{error}");
}

#[test]
fn local_records_verify_fields_mutation_and_aliases() {
    let inferred = "// @verified\n// @requires x == 1\n// @ensures result == 3\nfunction f(x: number): number { const p = { a: x, b: 2 }; return p.a + p.b; }\n";
    let report =
        verify_source("records.ts", inferred, Mode::Gradual).expect("record literal should lower");
    assert!(!report.has_failures(), "{:?}", report.functions);

    let annotated = "// @verified\n// @requires x == 5\n// @ensures result == 5\nfunction f(x: number): number { const p: { a: number; b: boolean } = { a: x, b: x > 0 }; return p.b ? p.a : 0; }\n";
    let report = verify_source("records-typed.ts", annotated, Mode::Gradual)
        .expect("typed record literal should lower");
    assert!(!report.has_failures(), "{:?}", report.functions);

    let scalars = "// @verified\n// @ensures result == 3\nfunction f(): number { const p = { ok: true, label: \"abc\" }; return p.ok ? p.label.length : 0; }\n";
    let report = verify_source("records-scalars.ts", scalars, Mode::Gradual)
        .expect("record scalar fields should lower");
    assert!(!report.has_failures(), "{:?}", report.functions);

    let reassigned = "// @verified\n// @ensures result == 2\nfunction f(): number { let p = { a: 1 }; p = { a: 2 }; return p.a; }\n";
    let report = verify_source("records-reassign.ts", reassigned, Mode::Gradual)
        .expect("fresh record reassignment should lower");
    assert!(!report.has_failures(), "{:?}", report.functions);

    let mutation =
        "// @verified\nfunction f(): number { let p = { a: 1 }; p.a = 2; return p.a; }\n";
    assert!(!verify_source("records-mutate.ts", mutation, Mode::Gradual).unwrap().has_failures());

    let alias =
        "// @verified\nfunction f(): number { const p = { a: 1 }; const q = p; return q.a; }\n";
    assert!(!verify_source("records-alias.ts", alias, Mode::Gradual).unwrap().has_failures());

    let param = "// @verified\nfunction f(p: { a: number }): number { return p.a; }\n";
    let error = verify_source("records-param.ts", param, Mode::Gradual)
        .expect_err("record parameter should be rejected");
    assert!(error.contains("record types are only supported for local variables"), "{error}");

    let method = "// @verified\nfunction f(): number { const p = { a: 1, m() { return 2; } }; return p.a; }\n";
    let error = verify_source("records-method.ts", method, Mode::Gradual)
        .expect_err("object method should be rejected");
    assert!(error.contains("object literal"), "{error}");
}

#[test]
fn local_object_destructuring_reads_record_fields() {
    let literal = "// @verified\n// @ensures result == 3\nfunction f(): number { const { a, b } = { a: 1, b: 2 }; return a + b; }\n";
    let report = verify_source("object-destructure.ts", literal, Mode::Gradual)
        .expect("object literal destructuring should lower");
    assert!(!report.has_failures(), "{:?}", report.functions);

    let variable = "// @verified\n// @requires x == 4\n// @ensures result == 5\nfunction f(x: number): number { const p = { a: x, b: true }; const { a: z, b: ok } = p; return ok ? z + 1 : 0; }\n";
    let report = verify_source("object-destructure-var.ts", variable, Mode::Gradual)
        .expect("record variable destructuring should lower");
    assert!(!report.has_failures(), "{:?}", report.functions);

    let missing =
        "// @verified\nfunction f(): number { const p = { a: 1 }; const { b } = p; return b; }\n";
    let error = verify_source("object-destructure-missing.ts", missing, Mode::Gradual)
        .expect_err("missing property should be rejected");
    assert!(error.contains("no property b"), "{error}");

    let rest =
        "// @verified\nfunction f(): number { const { a, ...rest } = { a: 1, b: 2 }; return a; }\n";
    let error = verify_source("object-destructure-rest.ts", rest, Mode::Gradual)
        .expect_err("object rest should be rejected");
    assert!(error.contains("rest elements in object destructuring"), "{error}");
}

#[test]
fn stage0_scope_shadowing_and_record_snapshot_regressions() {
    let stale_bool_array = "// @verified\n// @ensures result == 1\nfunction f(s: string): number { { let a = [true]; } { let a = s; return a.length; } }\n";
    let report = verify_source("scope-bool.ts", stale_bool_array, Mode::Gradual)
        .expect("source should lower");
    assert!(report.has_failures(), "expired bool array must not satisfy string length");

    let shadowed_record = "// @verified\n// @ensures result == 2\nfunction f(): number { const p = { a: 1 }; { let p: string = \"xy\"; return p.length; } }\n";
    let report = verify_source("record-shadow.ts", shadowed_record, Mode::Gradual)
        .expect("shadowed record source should lower");
    assert!(!report.has_failures(), "{:?}", report.functions);

    let bool_reassign = "// @verified\n// @ensures result == 0\nfunction f(): number { let flags: boolean[] = [true]; flags = [false]; return flags[0] ? 1 : 0; }\n";
    let report = verify_source("bool-reassign.ts", bool_reassign, Mode::Gradual)
        .expect("boolean array reassignment should lower");
    assert!(!report.has_failures(), "{:?}", report.functions);

    let unused_initializer = "// @trusted\n// @requires x > 0\n// @ensures result == x\nfunction g(x: number): number { return x; }\n// @verified\nfunction f(): number { const p = { a: 1, b: g(0) }; return p.a; }\n";
    let report = verify_source("record-unused.ts", unused_initializer, Mode::Gradual)
        .expect("record unused initializer should lower");
    assert!(report.has_failures(), "unused record initializer precondition must be checked");

    let snapshot = "// @verified\n// @requires x == 1\n// @ensures result == old(x)\nfunction f(x: number): number { const p = { a: x }; x = 0; return p.a; }\n";
    let report = verify_source("record-snapshot.ts", snapshot, Mode::Gradual)
        .expect("record snapshot should lower");
    assert!(!report.has_failures(), "{:?}", report.functions);

    let false_snapshot = "// @verified\n// @requires x == 1\n// @ensures result == 0\nfunction f(x: number): number { const p = { a: x }; x = 0; return p.a; }\n";
    let report = verify_source("record-snapshot-false.ts", false_snapshot, Mode::Gradual)
        .expect("record snapshot false claim should lower");
    assert!(report.has_failures(), "record field must keep the old parameter value");

    let missing = "// @verified\nfunction f(): number { const p: { a: number; b: number } = { a: 1 }; return p.a; }\n";
    let error = verify_source("record-missing.ts", missing, Mode::Gradual)
        .expect_err("missing record field should be rejected");
    assert!(error.contains("does not match its annotation"), "{error}");
}

#[test]
fn dynamic_array_indices_use_exact_membership_obligations() {
    let numeric = "// @verified\n// @requires i == 0 || i == 1\n// @ensures result >= 10\nfunction f(i: number): number { const a = [10, 20]; return a[i]; }\n";
    let report = verify_source("dynamic-index.ts", numeric, Mode::Gradual)
        .expect("dynamic index should lower");
    assert!(!report.has_failures(), "{:?}", report.functions);

    let boolean = "// @verified\n// @requires i == 1\n// @ensures result == 0\nfunction f(i: number): number { const flags = [true, false]; return flags[i] ? 1 : 0; }\n";
    let report = verify_source("dynamic-bool-index.ts", boolean, Mode::Gradual)
        .expect("dynamic boolean index should lower");
    assert!(!report.has_failures(), "{:?}", report.functions);

    let unbounded =
        "// @verified\nfunction f(i: number): number { const a = [10, 20]; return a[i]; }\n";
    let report = verify_source("dynamic-unbounded.ts", unbounded, Mode::Gradual)
        .expect("unbounded dynamic index should lower");
    assert!(report.has_failures(), "{:?}", report.functions);
    assert!(
        report.functions[0]
            .obligations
            .iter()
            .any(|obligation| obligation.name == "array-index-bounds" && !obligation.proved),
        "{:?}",
        report.functions[0].obligations
    );

    let interval_only = "// @verified\n// @requires 0 <= i && i < 2\nfunction f(i: number): number { const a = [10, 20]; return a[i]; }\n";
    let report = verify_source("dynamic-interval.ts", interval_only, Mode::Gradual)
        .expect("interval bounds should lower");
    assert!(report.has_failures(), "rational 0.5 must not pass integer membership");

    let constant_oob =
        "// @verified\nfunction f(): number { const a = [10, 20]; return a[0 + 2]; }\n";
    let report = verify_source("dynamic-const-oob.ts", constant_oob, Mode::Gradual)
        .expect("constant folded index should lower");
    assert!(report.has_failures(), "{:?}", report.functions);

    let awaited = "// @verified\nasync function f(i: number): Promise<number> { const a = [10, 20]; return a[await i]; }\n";
    let error = verify_source("dynamic-await.ts", awaited, Mode::Gradual)
        .expect_err("awaited dynamic index should be rejected");
    assert!(error.contains("awaited dynamic array indices"), "{error}");
}

#[test]
fn dynamic_array_writes_update_slots_functionally() {
    let numeric = "// @verified\n// @requires i == 0\n// @ensures result == 5\nfunction f(i: number): number { let a = [10, 20]; a[i] = 5; return a[0]; }\n// @verified\n// @requires i == 1\n// @ensures result == 10\nfunction g(i: number): number { let a = [10, 20]; a[i] = 5; return a[0]; }\n";
    let report = verify_source("dynamic-write.ts", numeric, Mode::Gradual)
        .expect("dynamic writes should lower");
    assert!(!report.has_failures(), "{:?}", report.functions);

    let boolean = "// @verified\n// @requires i == 1\n// @ensures result == true\nfunction f(i: number): boolean { let flags = [false, false]; flags[i] = true; return flags[1]; }\n";
    let report = verify_source("dynamic-bool-write.ts", boolean, Mode::Gradual)
        .expect("boolean dynamic writes should lower");
    assert!(!report.has_failures(), "{:?}", report.functions);

    let uncovered = "// @verified\n// @requires i == 1\n// @ensures result == 5\nfunction f(i: number): number { let a = [10, 20]; a[i] = 5; return a[0]; }\n";
    let report = verify_source("dynamic-write-uncovered.ts", uncovered, Mode::Gradual)
        .expect("uncovered write should lower");
    assert!(report.has_failures(), "writing slot 1 must not change slot 0");

    let unbounded = "// @verified\nfunction f(i: number): number { let a = [10, 20]; a[i] = 5; return a[0]; }\n";
    let report = verify_source("dynamic-write-bounds.ts", unbounded, Mode::Gradual)
        .expect("unbounded write should lower");
    assert!(
        report.functions[0]
            .obligations
            .iter()
            .any(|obligation| obligation.name == "array-index-bounds" && !obligation.proved),
        "{:?}",
        report.functions[0].obligations
    );

    let conditional_rhs = "// @verified\n// @requires flag\n// @ensures result == 3\nfunction f(flag: boolean): number { let a = [1, 2]; a[0] = flag ? 3 : 4; return a[0]; }\n";
    let report = verify_source("dynamic-write-conditional.ts", conditional_rhs, Mode::Gradual)
        .expect("conditional dynamic write should lower");
    assert!(!report.has_failures(), "{:?}", report.functions);
}

#[test]
fn array_spread_copies_have_independent_slots() {
    let numbers = "// @verified\n// @ensures result == 1\nfunction f(): number { let a = [1, 2]; const copy = [...a]; a[0] = 9; return copy[0]; }\n";
    let report =
        verify_source("copy-number.ts", numbers, Mode::Gradual).expect("numeric copy should lower");
    assert!(!report.has_failures(), "{:?}", report.functions);

    let reverse = "// @verified\n// @ensures result == 1\nfunction f(): number { let a = [1, 2]; const copy = [...a]; copy[0] = 9; return a[0]; }\n";
    let report = verify_source("copy-number-rev.ts", reverse, Mode::Gradual)
        .expect("numeric copy mutation should lower");
    assert!(!report.has_failures(), "{:?}", report.functions);

    let booleans = "// @verified\n// @ensures result == true\nfunction f(): boolean { let a = [true, false]; const copy = [...a]; a[0] = false; return copy[0]; }\n";
    let report = verify_source("copy-boolean.ts", booleans, Mode::Gradual)
        .expect("boolean copy should lower");
    assert!(!report.has_failures(), "{:?}", report.functions);

    let strings = "// @verified\n// @ensures result == 1\nfunction f(): number { let parts = \"a,b\".split(\",\"); const copy = [...parts]; parts[0] = \"x\"; return copy[0] == \"a\" ? 1 : 0; }\n";
    let report =
        verify_source("copy-string.ts", strings, Mode::Gradual).expect("string copy should lower");
    assert!(!report.has_failures(), "{:?}", report.functions);

    let awaited = "async function f(): Promise<number> { let a = [1, 2]; const copy = [...(await a)]; return copy[0]; }\n";
    let error =
        lower_source("copy-await.ts", awaited).expect_err("awaited copy should be rejected");
    assert!(error.contains("awaited array spread copies"), "{error}");
}

#[test]
fn local_array_push_and_pop_update_lengths_and_values() {
    let push = "// @verified\n// @ensures result == 6\nfunction f(): number { let a = [1, 2]; let n = a.push(3); return a.length + n; }\n";
    let report = verify_source("push.ts", push, Mode::Gradual).expect("push should lower");
    assert!(!report.has_failures(), "{:?}", report.functions);

    let pop_number = "// @verified\n// @ensures result == 12\nfunction f(): number { let a = [1, 2]; let last = a.pop(); return a.length * 10 + last; }\n";
    let report = verify_source("pop-number.ts", pop_number, Mode::Gradual)
        .expect("numeric pop should lower");
    assert!(!report.has_failures(), "{:?}", report.functions);

    let pop_boolean = "// @verified\n// @ensures result == 0\nfunction f(): number { let a = [true, false]; let last = a.pop(); return last ? 1 : 0; }\n";
    let report = verify_source("pop-boolean.ts", pop_boolean, Mode::Gradual)
        .expect("boolean pop should lower");
    assert!(!report.has_failures(), "{:?}", report.functions);

    let pop_string = "// @verified\n// @ensures result == 1\nfunction f(): number { let a = [\"x\", \"y\"]; let last = a.pop(); return a.length; }\n";
    let report =
        verify_source("pop-string.ts", pop_string, Mode::Gradual).expect("string pop should lower");
    assert!(!report.has_failures(), "{:?}", report.functions);

    let empty_pop = "// @verified\nfunction f(): number { let a: number[] = []; let last = a.pop(); return 0; }\n";
    let report =
        verify_source("pop-empty.ts", empty_pop, Mode::Gradual).expect("empty pop should lower");
    assert!(report.has_failures(), "popping an empty array must be rejected");

    let iterated_push = "// @verified\nfunction f(): number { let a = [1, 2]; for (const x of a) { a.push(x); } return 0; }\n";
    let error = verify_source("push-iterated.ts", iterated_push, Mode::Gradual)
        .expect_err("mutating an iterated array should be rejected");
    assert!(error.contains("assignment to an element of a"), "{error}");
}

#[test]
fn local_map_and_set_literals_verify_static_queries() {
    let map_number = "// @verified\n// @requires x == 5\n// @ensures result == 6\nfunction f(x: number): number { const m = new Map<string, number>([[\"a\", 1], [\"b\", x]]); return m.get(\"a\") + m.get(\"b\"); }\n";
    let report = verify_source("map-number.ts", map_number, Mode::Gradual)
        .expect("map literal should lower");
    assert!(!report.has_failures(), "{:?}", report.functions);

    let map_size = "// @verified\n// @ensures result == 2\nfunction f(): number { const m = new Map<string, boolean>([[\"a\", true], [\"b\", false]]); return m.size + (m.has(\"a\") ? 1 : 0) - 1; }\n";
    let report =
        verify_source("map-size.ts", map_size, Mode::Gradual).expect("map query should lower");
    assert!(!report.has_failures(), "{:?}", report.functions);

    let set_number = "// @verified\n// @ensures result == 3\nfunction f(): number { const s: Set<number> = new Set([1, 2, 2, 3]); return s.size + (s.has(2) ? 0 : 10) + (s.has(4) ? 10 : 0); }\n";
    let report = verify_source("set-number.ts", set_number, Mode::Gradual)
        .expect("set literal should lower");
    assert!(!report.has_failures(), "{:?}", report.functions);

    let set_string = "// @verified\n// @ensures result == true\nfunction f(): boolean { const s = new Set<string>([\"x\", \"y\"]); return s.has(\"x\") && !s.has(\"z\"); }\n";
    let report = verify_source("set-string.ts", set_string, Mode::Gradual)
        .expect("set membership should lower");
    assert!(!report.has_failures(), "{:?}", report.functions);

    let missing = "// @verified\nfunction f(): number { const m = new Map<string, number>([[\"a\", 1]]); return m.get(\"c\"); }\n";
    let error = verify_source("map-missing.ts", missing, Mode::Gradual)
        .expect_err("missing map key should be rejected");
    assert!(error.contains("Map key s:c is not known"), "{error}");

    let dynamic_key = "// @verified\nfunction f(k: string): number { const m = new Map<string, number>([[\"a\", 1]]); return m.get(k); }\n";
    let error = verify_source("map-dynamic-key.ts", dynamic_key, Mode::Gradual)
        .expect_err("dynamic map key should be rejected");
    assert!(error.contains("Map lookups require a scalar literal key"), "{error}");

    let mutation = "// @verified\nfunction f(): number { const m = new Map<string, number>([[\"a\", 1]]); m.set(\"b\", 2); return m.size; }\n";
    let error = verify_source("map-mutation.ts", mutation, Mode::Gradual)
        .expect_err("map mutation should be rejected");
    assert_ne!(error, "");

    let unused_duplicate = "// @trusted\n// @requires x > 0\n// @ensures result == x\nfunction g(x: number): number { return x; }\n// @verified\nfunction f(): number { const m = new Map<string, number>([[\"a\", g(0)], [\"a\", 1]]); return m.get(\"a\"); }\n";
    let report = verify_source("map-duplicate.ts", unused_duplicate, Mode::Gradual)
        .expect("duplicate map keys should lower");
    assert!(report.has_failures(), "overwritten map value initializer must still be checked");
}

#[test]
fn tuple_types_and_mixed_destructuring_verify_and_reject_unsupported_forms() {
    let tuple = "// @verified\n// @requires x == 2\n// @ensures result == 3\nfunction f(x: number): number { const t: [number, boolean] = [x, x > 0]; return t[1] ? t[0] + 1 : 0; }\n// @verified\n// @ensures result == 2\nfunction g(): number { const t: [number, boolean] = [1, true]; return t.length; }\n";
    let report = verify_source("tuple.ts", tuple, Mode::Gradual).expect("tuple should lower");
    assert!(!report.has_failures(), "{:?}", report.functions);

    let mixed_pattern = "// @verified\n// @ensures result == 1\nfunction f(): number { const [a, b] = [1, true]; return b ? a : 0; }\n";
    let report = verify_source("tuple-destructure.ts", mixed_pattern, Mode::Gradual)
        .expect("mixed array literal destructuring should lower");
    assert!(!report.has_failures(), "{:?}", report.functions);

    let tuple_pattern = "// @verified\n// @requires x == 4\n// @ensures result == 4\nfunction f(x: number): number { const t: [number, boolean] = [x, true]; const [a, ok]: [number, boolean] = t; return ok ? a : 0; }\n";
    let report = verify_source("tuple-pattern.ts", tuple_pattern, Mode::Gradual)
        .expect("tuple destructuring should lower");
    assert!(!report.has_failures(), "{:?}", report.functions);

    let tuple_string = "// @verified\n// @ensures result == 3\nfunction f(): number { const t: [string, number] = [\"abc\", 1]; return t[0].length; }\n";
    let report = verify_source("tuple-string.ts", tuple_string, Mode::Gradual)
        .expect("tuple string element should lower");
    assert!(!report.has_failures(), "{:?}", report.functions);

    let extra_eval = "// @trusted\n// @requires x > 0\n// @ensures result == x\nfunction g(x: number): number { return x; }\n// @verified\nfunction f(): number { const [a] = [1, g(0)]; return a; }\n";
    let report = verify_source("tuple-extra.ts", extra_eval, Mode::Gradual)
        .expect("extra destructured elements should lower");
    assert!(report.has_failures(), "all literal elements must still be evaluated");

    let too_long =
        "// @verified\nfunction f(): number { const [a, b, c] = [1, true]; return a; }\n";
    let error = verify_source("tuple-too-long.ts", too_long, Mode::Gradual)
        .expect_err("too-long pattern should be rejected");
    assert!(error.contains("more elements than the array literal"), "{error}");

    let mismatch = "// @verified\nfunction f(): number { const t: [number, boolean] = [1, 2]; return t[0]; }\n";
    let error = verify_source("tuple-mismatch.ts", mismatch, Mode::Gradual)
        .expect_err("tuple element mismatch should be rejected");
    assert!(error.contains("tuple element 1"), "{error}");

    let alias = "// @verified\nfunction f(): number { const t: [number, boolean] = [1, true]; const q = t; return q[0]; }\n";
    let error = verify_source("tuple-alias.ts", alias, Mode::Gradual)
        .expect_err("tuple alias should be rejected");
    assert!(error.contains("tuple variable t cannot be used as a value"), "{error}");

    let bounds = "// @verified\nfunction f(): number { const t: [number, boolean] = [1, true]; return t[2]; }\n";
    let error = verify_source("tuple-bounds.ts", bounds, Mode::Gradual)
        .expect_err("out-of-bounds tuple index should be rejected");
    assert!(error.contains("tuple index 2 out of bounds"), "{error}");

    let assign = "// @verified\nfunction f(): number { const t: [number, boolean] = [1, true]; t[0] = 2; return t[0]; }\n";
    let error = verify_source("tuple-assign.ts", assign, Mode::Gradual)
        .expect_err("tuple element assignment should be rejected");
    assert!(error.contains("tuple elements cannot be assigned"), "{error}");
}

#[test]
fn restricted_for_in_enumerates_closed_record_keys_in_creation_order() {
    let order = "// @verified\n// @ensures result == 12\nfunction f(): number { const p = { b: 1, a: 2 }; let out = 0; for (const k in p) { out = out * 10 + (k == \"b\" ? 1 : 2); } return out; }\n";
    let report = verify_source("for-in-order.ts", order, Mode::Gradual)
        .expect("for-in over record should lower");
    assert!(!report.has_failures(), "{:?}", report.functions);

    let control = "// @verified\n// @ensures result == 1\nfunction f(): number { const p = { a: 1, b: 2 }; let count = 0; for (const k in p) { if (k == \"a\") continue; count = count + 1; } return count; }\n// @verified\n// @ensures result == 1\nfunction g(): number { const p = { a: 1, b: 2 }; let count = 0; for (const k in p) { if (k == \"b\") break; count = count + 1; } return count; }\n";
    let report = verify_source("for-in-control.ts", control, Mode::Gradual)
        .expect("for-in control flow should lower");
    assert!(!report.has_failures(), "{:?}", report.functions);

    let array = "// @verified\nfunction f(): number { let a = [1, 2]; let count = 0; for (const k in a) { count = count + 1; } return count; }\n";
    let error = verify_source("for-in-array.ts", array, Mode::Gradual)
        .expect_err("for-in over array should be rejected");
    assert!(error.contains("for-in iterable must be a local record variable"), "{error}");

    let literal = "// @verified\nfunction f(): number { let count = 0; for (const k in { a: 1 }) { count = count + 1; } return count; }\n";
    let error = verify_source("for-in-literal.ts", literal, Mode::Gradual)
        .expect_err("for-in over object literal should be rejected");
    assert!(error.contains("for-in iterable must be a local record variable"), "{error}");

    let typed = "// @verified\nfunction f(): number { const p = { a: 1 }; let count = 0; for (const k: string in p) { count = count + 1; } return count; }\n";
    let error = verify_source("for-in-typed.ts", typed, Mode::Gradual)
        .expect_err("typed for-in binding should be rejected");
    assert!(error.contains("for-in loop variable must not have a type annotation"), "{error}");

    let annotated = "// @verified\nfunction f(): number { const p = { a: 1 }; let count = 0;\n// @invariant true\nfor (const k in p) { count = count + 1; } return count; }\n";
    let error = verify_source("for-in-annotated.ts", annotated, Mode::Gradual)
        .expect_err("annotated for-in should be rejected");
    assert!(error.contains("loop annotations on for-in"), "{error}");
}

#[test]
fn no_throw_contract_checks_escaping_throws_and_calls() {
    let safe = "// @verified\n// @no_throw\n// @requires x == 1\n// @ensures result == 1\nfunction f(x: number): number { return x; }\n";
    let report = verify_source("no-throw-safe.ts", safe, Mode::Gradual)
        .expect("no_throw safe function should verify");
    assert!(!report.has_failures(), "{:?}", report.functions);

    let caught = "// @verified\n// @no_throw\n// @ensures result == 1\nfunction f(): number { try { throw 1; } catch { } return 1; }\n";
    let report = verify_source("no-throw-caught.ts", caught, Mode::Gradual)
        .expect("caught throw should verify no_throw");
    assert!(!report.has_failures(), "{:?}", report.functions);

    let unreachable = "// @verified\n// @no_throw\n// @requires x <= 0\nfunction f(x: number): number { if (x > 0) { throw 1; } return 0; }\n";
    let report = verify_source("no-throw-unreachable.ts", unreachable, Mode::Gradual)
        .expect("unreachable throw should verify no_throw");
    assert!(!report.has_failures(), "{:?}", report.functions);

    let escaping = "// @verified\n// @no_throw\n// @ensures result == 0\nfunction f(flag: boolean): number { if (flag) throw 1; return 0; }\n";
    let report = verify_source("no-throw-main.ts", escaping, Mode::Gradual)
        .expect("escaping throw should lower");
    assert!(report.has_failures(), "escaping throw must fail @no_throw");
    assert!(
        report.functions[0]
            .obligations
            .iter()
            .any(|obligation| obligation.name == "no-throw" && !obligation.proved),
        "{:?}",
        report.functions[0].obligations
    );

    let call_refused = "// @verified\n// @ensures result == 0\nfunction mayThrow(flag: boolean): number { if (flag) throw 1; return 0; }\n// @verified\n// @no_throw\n// @ensures result == 0\nfunction caller(flag: boolean): number { return mayThrow(flag); }\n";
    let report = verify_source("no-throw-call.ts", call_refused, Mode::Gradual)
        .expect("no_throw caller report should be produced");
    assert!(report.has_failures(), "no_throw caller of throwing function must fail");
    assert!(
        report
            .functions
            .iter()
            .any(|function| function.errors.iter().any(|error| error.contains("that may throw"))),
        "{:?}",
        report.functions
    );

    let call_safe = "// @verified\n// @no_throw\n// @ensures result == x\nfunction safeCallee(x: number): number { return x; }\n// @verified\n// @no_throw\n// @requires x == 2\n// @ensures result == 2\nfunction caller(x: number): number { return safeCallee(x); }\n";
    let report = verify_source("no-throw-call-safe.ts", call_safe, Mode::Gradual)
        .expect("no_throw call to no_throw callee should verify");
    assert!(!report.has_failures(), "{:?}", report.functions);
}

#[test]
fn extended_contracts_and_local_records() {
    let source = include_str!("../fixtures/extensions.ts");
    let report =
        verify_source("extensions.ts", source, Mode::Strict).expect("lower extended fixture");
    assert!(!report.has_failures(), "{:?}", report.functions);
    for (before, after) in [
        ("result == 5", "result == 3"),
        ("exception == old(n)", "exception == old(n) + 1"),
        ("exception == old(x)", "exception == old(x) + 1"),
        ("2 * old(x) + 1", "2 * old(x) + 2"),
        ("echo(\"ready\")", "echo(\"wrong\")"),
    ] {
        let wrong = source.replace(before, after);
        let report =
            verify_source("extensions.ts", &wrong, Mode::Strict).expect("lower negative case");
        assert!(report.has_failures(), "accepted {after}");
    }
}

#[test]
fn extensions_reject_unmodeled_effects() {
    for source in [
        "function f(): number { let p = { x: 1 }; const q = p; p = { x: 2 }; return q.x; }",
        "function f(): number { let p = { x: 1 }; p = { x: 2 }; const q = p; return q.x; }",
        "class C { static { throw 1; } }",
        "enum E { X = Math.random() }",
        "function f<T>(x: T): T { return x; }",
        "function f(x: string | number): number { return 1; }",
        "function* values() { yield Math.random(); }",
        "async function f(): Promise<number> { const [x] = await Promise.all([Promise.reject(1)]); return x; }",
        "function f(): number { outer: while (true) { for (const x of [1]) break outer; } return 0; }",
    ] {
        assert!(lower_source("unsupported.ts", source).is_err(), "accepted {source}");
    }
}

#[test]
fn extended_contracts_do_not_prove_false_claims() {
    for source in [
        "// @signals exception == 1\nfunction f(): number { try { throw 1; } finally { throw 2; } }",
        "// @signals exception == 1\nfunction f(): number { throw { code: 1 }; }",
        "// @ensures result >= 0\nfunction f(x: number, y: number): number { return x*y; }",
        "// @ensures result.length == 1\nfunction f(): string { return \"🌍\"; }",
        "// @ensures result == old(s)\nfunction f(s: string): string { s = \"changed\"; return s; }",
        "// @signals exception == x\nfunction fail(x: number): number { throw x; }\n// @no_throw\nfunction caller(): number { return fail(3); }",
    ] {
        let report =
            verify_source("negative.ts", source, Mode::Strict).expect("lower negative fixture");
        assert!(report.has_failures(), "accepted {source}");
    }
}
