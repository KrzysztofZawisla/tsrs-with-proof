use std::collections::BTreeMap;

use tsrs_proof::core::{
    CoreError, CoreExpr, CoreProgram, CoreType, Op, Value, compile, eval_bytecode, eval_expr,
    from_function, run_compiled, run_program, translation_validation, verify_function_core,
};
use tsrs_proof::lower::lower_source;

fn int(value: i128) -> CoreExpr {
    CoreExpr::Int(value)
}

fn var(name: &str) -> CoreExpr {
    CoreExpr::Var(name.to_owned())
}

fn add(left: CoreExpr, right: CoreExpr) -> CoreExpr {
    CoreExpr::Add(Box::new(left), Box::new(right))
}

fn mul(left: CoreExpr, right: CoreExpr) -> CoreExpr {
    CoreExpr::Mul(Box::new(left), Box::new(right))
}

fn neg(value: CoreExpr) -> CoreExpr {
    CoreExpr::Neg(Box::new(value))
}

fn lt(left: CoreExpr, right: CoreExpr) -> CoreExpr {
    CoreExpr::Lt(Box::new(left), Box::new(right))
}

fn if_expr(condition: CoreExpr, then_branch: CoreExpr, else_branch: CoreExpr) -> CoreExpr {
    CoreExpr::If(Box::new(condition), Box::new(then_branch), Box::new(else_branch))
}

fn let_expr(name: &str, value: CoreExpr, body: CoreExpr) -> CoreExpr {
    CoreExpr::Let(name.to_owned(), Box::new(value), Box::new(body))
}

#[test]
fn compile_and_run_addition() {
    let expression = add(int(1), int(2));
    let code = compile(&expression);
    let env = BTreeMap::new();
    assert_eq!(eval_expr(&expression, &env), Ok(Value::Int(3)));
    assert_eq!(eval_bytecode(&code, &env), Ok(Value::Int(3)));
}

#[test]
fn translation_validation_for_if() {
    let body = if_expr(lt(var("x"), int(0)), neg(var("x")), var("x"));
    let program = CoreProgram { params: vec![("x".to_owned(), CoreType::Int)], body };
    let report = translation_validation(&program).expect("if should validate");
    assert_eq!(report.paths.len(), 2);
    let env = BTreeMap::from([("x".to_owned(), Value::Int(-5))]);
    assert_eq!(run_program(&program, &env), Ok(Value::Int(5)));
    assert_eq!(run_compiled(&program, &env), Ok(Value::Int(5)));
    let env = BTreeMap::from([("x".to_owned(), Value::Int(3))]);
    assert_eq!(run_program(&program, &env), Ok(Value::Int(3)));
    assert_eq!(run_compiled(&program, &env), Ok(Value::Int(3)));
}

#[test]
fn translation_validation_for_nested_if() {
    let body =
        if_expr(lt(var("x"), int(0)), int(0), if_expr(lt(var("x"), int(1)), int(1), var("x")));
    let program = CoreProgram { params: vec![("x".to_owned(), CoreType::Int)], body };
    let report = translation_validation(&program).expect("nested if should validate");
    assert_eq!(report.paths.len(), 3);
    let env = BTreeMap::from([("x".to_owned(), Value::Int(-1))]);
    assert_eq!(run_program(&program, &env), Ok(Value::Int(0)));
    assert_eq!(run_compiled(&program, &env), Ok(Value::Int(0)));
    let env = BTreeMap::from([("x".to_owned(), Value::Int(0))]);
    assert_eq!(run_program(&program, &env), Ok(Value::Int(1)));
    assert_eq!(run_compiled(&program, &env), Ok(Value::Int(1)));
    let env = BTreeMap::from([("x".to_owned(), Value::Int(2))]);
    assert_eq!(run_program(&program, &env), Ok(Value::Int(2)));
    assert_eq!(run_compiled(&program, &env), Ok(Value::Int(2)));
}

#[test]
fn translation_validation_for_let() {
    let body = let_expr("y", add(var("x"), int(1)), mul(var("y"), int(2)));
    let program = CoreProgram { params: vec![("x".to_owned(), CoreType::Int)], body };
    let report = translation_validation(&program).expect("let should validate");
    assert_eq!(report.paths.len(), 1);
    let env = BTreeMap::from([("x".to_owned(), Value::Int(3))]);
    assert_eq!(run_program(&program, &env), Ok(Value::Int(8)));
    assert_eq!(run_compiled(&program, &env), Ok(Value::Int(8)));
}

#[test]
fn translation_validation_for_boolean_if() {
    let body = if_expr(var("flag"), CoreExpr::Bool(true), CoreExpr::Bool(false));
    let program = CoreProgram { params: vec![("flag".to_owned(), CoreType::Bool)], body };
    let report = translation_validation(&program).expect("boolean if should validate");
    assert_eq!(report.paths.len(), 2);
    let env = BTreeMap::from([("flag".to_owned(), Value::Bool(true))]);
    assert_eq!(run_program(&program, &env), Ok(Value::Bool(true)));
    assert_eq!(run_compiled(&program, &env), Ok(Value::Bool(true)));
    let env = BTreeMap::from([("flag".to_owned(), Value::Bool(false))]);
    assert_eq!(run_program(&program, &env), Ok(Value::Bool(false)));
    assert_eq!(run_compiled(&program, &env), Ok(Value::Bool(false)));
}

#[test]
fn translation_validation_for_boolean_equality() {
    let body = CoreExpr::Eq(Box::new(CoreExpr::Bool(true)), Box::new(CoreExpr::Bool(false)));
    let program = CoreProgram { params: Vec::new(), body };
    let report = translation_validation(&program).expect("boolean equality should validate");
    assert_eq!(report.paths.len(), 1);
    let env = BTreeMap::new();
    assert_eq!(run_program(&program, &env), Ok(Value::Bool(false)));
    assert_eq!(run_compiled(&program, &env), Ok(Value::Bool(false)));
}

#[test]
fn translation_validation_for_shadowing_let() {
    let body = let_expr("x", int(1), let_expr("x", int(2), var("x")));
    let program = CoreProgram { params: Vec::new(), body };
    let report = translation_validation(&program).expect("shadowing let should validate");
    assert_eq!(report.paths.len(), 1);
    let env = BTreeMap::new();
    assert_eq!(run_program(&program, &env), Ok(Value::Int(2)));
    assert_eq!(run_compiled(&program, &env), Ok(Value::Int(2)));
}

#[test]
fn nonlinear_multiplication_validates_matching_bytecode() {
    let body = mul(var("x"), var("y"));
    let program = CoreProgram {
        params: vec![("x".to_owned(), CoreType::Int), ("y".to_owned(), CoreType::Int)],
        body,
    };
    assert!(translation_validation(&program).is_ok());
}

#[test]
fn bytecode_underflow_is_rejected() {
    let code = vec![Op::Add];
    assert!(eval_bytecode(&code, &BTreeMap::new()).is_err());
}

#[test]
fn bytecode_scopes_work() {
    let code = vec![
        Op::EnterScope,
        Op::PushInt(1),
        Op::StoreVar("x".to_owned()),
        Op::LoadVar("x".to_owned()),
        Op::ExitScope,
        Op::Halt,
    ];
    assert_eq!(eval_bytecode(&code, &BTreeMap::new()), Ok(Value::Int(1)));
}

#[test]
fn core_pipeline_accepts_sign_function() {
    let source = include_str!("../fixtures/basic.ts");
    let program = lower_source("basic.ts", source).expect("basic fixture should lower");
    let sign =
        program.functions.iter().find(|function| function.name == "sign").expect("sign function");
    let core = from_function(sign).expect("sign should lower to core");
    assert_eq!(core.typecheck(), Ok(CoreType::Int));
    let report = verify_function_core(sign).expect("sign should validate");
    assert!(report.verified);
    assert_eq!(report.paths, 2);
}

#[test]
fn core_pipeline_rejects_await() {
    let source = "
        async function direct(x: number): Promise<number> { return await x; }
        async function numeric(x: number): Promise<number> { return 1 + await x; }
        async function logical(b: boolean): Promise<boolean> { return !(await b); }
    ";
    let program = lower_source("async.ts", source).expect("async functions should lower");
    assert_eq!(program.functions.len(), 3);
    for function in &program.functions {
        let error = from_function(function).expect_err("await must stay out of the core subset");
        assert!(
            matches!(&error, CoreError::Unsupported(message) if message.contains("await")),
            "{}: {error}",
            function.name
        );
    }
}
