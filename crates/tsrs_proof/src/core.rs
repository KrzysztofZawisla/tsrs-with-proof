//! A tiny core language, a bytecode compiler, and translation validation.
//!
//! The core language is deliberately small: integers, booleans, linear
//! arithmetic, comparisons, `if` and `let`.  The compiler emits a stack
//! machine.  [`translation_validation`] symbolically executes both the source
//! expression and the compiled bytecode and checks, with the kernel, that
//! every path computes the same value.

use std::collections::BTreeMap;
use std::fmt;

use serde::Serialize;

use crate::ir::{BoolExpr, CmpOp, Expr, Function, NumExpr, Stmt, Type};
use crate::kernel::{Formula, Proof, check, prove};

/// A type in the core language.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoreType {
    Int,
    Bool,
}

/// A core expression.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CoreExpr {
    Int(i128),
    Bool(bool),
    Var(String),
    Add(Box<CoreExpr>, Box<CoreExpr>),
    Sub(Box<CoreExpr>, Box<CoreExpr>),
    Mul(Box<CoreExpr>, Box<CoreExpr>),
    Neg(Box<CoreExpr>),
    Eq(Box<CoreExpr>, Box<CoreExpr>),
    Lt(Box<CoreExpr>, Box<CoreExpr>),
    Le(Box<CoreExpr>, Box<CoreExpr>),
    And(Box<CoreExpr>, Box<CoreExpr>),
    Or(Box<CoreExpr>, Box<CoreExpr>),
    Not(Box<CoreExpr>),
    If(Box<CoreExpr>, Box<CoreExpr>, Box<CoreExpr>),
    Let(String, Box<CoreExpr>, Box<CoreExpr>),
}

impl CoreExpr {
    /// Type-check the expression in `env`.
    pub fn ty(&self, env: &BTreeMap<String, CoreType>) -> Result<CoreType, String> {
        match self {
            CoreExpr::Int(_) => Ok(CoreType::Int),
            CoreExpr::Bool(_) => Ok(CoreType::Bool),
            CoreExpr::Var(name) => {
                env.get(name).copied().ok_or_else(|| format!("unbound core variable {name}"))
            }
            CoreExpr::Add(left, right)
            | CoreExpr::Sub(left, right)
            | CoreExpr::Mul(left, right) => {
                require_type(left, env, CoreType::Int)?;
                require_type(right, env, CoreType::Int)?;
                Ok(CoreType::Int)
            }
            CoreExpr::Neg(value) => {
                require_type(value, env, CoreType::Int)?;
                Ok(CoreType::Int)
            }
            CoreExpr::Eq(left, right) => {
                let left_type = left.ty(env)?;
                let right_type = right.ty(env)?;
                if left_type != right_type {
                    return Err("equality operands have different types".to_owned());
                }
                Ok(CoreType::Bool)
            }
            CoreExpr::Lt(left, right) | CoreExpr::Le(left, right) => {
                require_type(left, env, CoreType::Int)?;
                require_type(right, env, CoreType::Int)?;
                Ok(CoreType::Bool)
            }
            CoreExpr::And(left, right) | CoreExpr::Or(left, right) => {
                require_type(left, env, CoreType::Bool)?;
                require_type(right, env, CoreType::Bool)?;
                Ok(CoreType::Bool)
            }
            CoreExpr::Not(value) => {
                require_type(value, env, CoreType::Bool)?;
                Ok(CoreType::Bool)
            }
            CoreExpr::If(condition, then_branch, else_branch) => {
                require_type(condition, env, CoreType::Bool)?;
                let then_type = then_branch.ty(env)?;
                let else_type = else_branch.ty(env)?;
                if then_type != else_type {
                    return Err("if branches have different types".to_owned());
                }
                Ok(then_type)
            }
            CoreExpr::Let(name, value, body) => {
                let value_type = value.ty(env)?;
                let mut inner = env.clone();
                inner.insert(name.clone(), value_type);
                body.ty(&inner)
            }
        }
    }
}

fn require_type(
    expression: &CoreExpr,
    env: &BTreeMap<String, CoreType>,
    expected: CoreType,
) -> Result<(), String> {
    let actual = expression.ty(env)?;
    if actual == expected { Ok(()) } else { Err(format!("expected {expected:?}, got {actual:?}")) }
}

/// A core program: parameters and a body expression.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoreProgram {
    pub params: Vec<(String, CoreType)>,
    pub body: CoreExpr,
}

impl CoreProgram {
    pub fn typecheck(&self) -> Result<CoreType, String> {
        let env = self.env();
        self.body.ty(&env)
    }

    fn env(&self) -> BTreeMap<String, CoreType> {
        self.params.iter().cloned().collect()
    }
}

/// A bytecode instruction.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Op {
    PushInt(i128),
    PushBool(bool),
    LoadVar(String),
    StoreVar(String),
    EnterScope,
    ExitScope,
    Add,
    Sub,
    Mul,
    Neg,
    Eq,
    Lt,
    Le,
    And,
    Or,
    Not,
    JumpIfFalse(usize),
    Jump(usize),
    Halt,
}

/// Compile a core expression to bytecode.
pub fn compile(expression: &CoreExpr) -> Vec<Op> {
    let mut code = Vec::new();
    compile_expr(expression, &mut code);
    code.push(Op::Halt);
    code
}

fn compile_expr(expression: &CoreExpr, code: &mut Vec<Op>) {
    match expression {
        CoreExpr::Int(value) => code.push(Op::PushInt(*value)),
        CoreExpr::Bool(value) => code.push(Op::PushBool(*value)),
        CoreExpr::Var(name) => code.push(Op::LoadVar(name.clone())),
        CoreExpr::Add(left, right) => {
            compile_expr(left, code);
            compile_expr(right, code);
            code.push(Op::Add);
        }
        CoreExpr::Sub(left, right) => {
            compile_expr(left, code);
            compile_expr(right, code);
            code.push(Op::Sub);
        }
        CoreExpr::Mul(left, right) => {
            compile_expr(left, code);
            compile_expr(right, code);
            code.push(Op::Mul);
        }
        CoreExpr::Neg(value) => {
            compile_expr(value, code);
            code.push(Op::Neg);
        }
        CoreExpr::Eq(left, right) => {
            compile_expr(left, code);
            compile_expr(right, code);
            code.push(Op::Eq);
        }
        CoreExpr::Lt(left, right) => {
            compile_expr(left, code);
            compile_expr(right, code);
            code.push(Op::Lt);
        }
        CoreExpr::Le(left, right) => {
            compile_expr(left, code);
            compile_expr(right, code);
            code.push(Op::Le);
        }
        CoreExpr::And(left, right) => {
            compile_expr(left, code);
            compile_expr(right, code);
            code.push(Op::And);
        }
        CoreExpr::Or(left, right) => {
            compile_expr(left, code);
            compile_expr(right, code);
            code.push(Op::Or);
        }
        CoreExpr::Not(value) => {
            compile_expr(value, code);
            code.push(Op::Not);
        }
        CoreExpr::If(condition, then_branch, else_branch) => {
            compile_expr(condition, code);
            let jump_if_false = code.len();
            code.push(Op::JumpIfFalse(0));
            compile_expr(then_branch, code);
            let jump_end = code.len();
            code.push(Op::Jump(0));
            let else_start = code.len();
            compile_expr(else_branch, code);
            let end = code.len();
            code[jump_if_false] = Op::JumpIfFalse(else_start);
            code[jump_end] = Op::Jump(end);
        }
        CoreExpr::Let(name, value, body) => {
            code.push(Op::EnterScope);
            compile_expr(value, code);
            code.push(Op::StoreVar(name.clone()));
            compile_expr(body, code);
            code.push(Op::ExitScope);
        }
    }
}

/// A runtime value.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Value {
    Int(i128),
    Bool(bool),
}

/// Evaluate a core expression directly.
pub fn eval_expr(expression: &CoreExpr, env: &BTreeMap<String, Value>) -> Result<Value, String> {
    match expression {
        CoreExpr::Int(value) => Ok(Value::Int(*value)),
        CoreExpr::Bool(value) => Ok(Value::Bool(*value)),
        CoreExpr::Var(name) => {
            env.get(name).cloned().ok_or_else(|| format!("unbound core variable {name}"))
        }
        CoreExpr::Add(left, right) => {
            let left = eval_int(left, env)?;
            let right = eval_int(right, env)?;
            left.checked_add(right).map(Value::Int).ok_or_else(|| "integer overflow".to_owned())
        }
        CoreExpr::Sub(left, right) => {
            let left = eval_int(left, env)?;
            let right = eval_int(right, env)?;
            left.checked_sub(right).map(Value::Int).ok_or_else(|| "integer overflow".to_owned())
        }
        CoreExpr::Mul(left, right) => {
            let left = eval_int(left, env)?;
            let right = eval_int(right, env)?;
            left.checked_mul(right).map(Value::Int).ok_or_else(|| "integer overflow".to_owned())
        }
        CoreExpr::Neg(value) => {
            let value = eval_int(value, env)?;
            value.checked_neg().map(Value::Int).ok_or_else(|| "integer overflow".to_owned())
        }
        CoreExpr::Eq(left, right) => {
            let left = eval_expr(left, env)?;
            let right = eval_expr(right, env)?;
            match (left, right) {
                (Value::Int(a), Value::Int(b)) => Ok(Value::Bool(a == b)),
                (Value::Bool(a), Value::Bool(b)) => Ok(Value::Bool(a == b)),
                _ => Err("equality operands have different types".to_owned()),
            }
        }
        CoreExpr::Lt(left, right) => {
            let left = eval_int(left, env)?;
            let right = eval_int(right, env)?;
            Ok(Value::Bool(left < right))
        }
        CoreExpr::Le(left, right) => {
            let left = eval_int(left, env)?;
            let right = eval_int(right, env)?;
            Ok(Value::Bool(left <= right))
        }
        CoreExpr::And(left, right) => {
            let left = eval_bool(left, env)?;
            let right = eval_bool(right, env)?;
            Ok(Value::Bool(left && right))
        }
        CoreExpr::Or(left, right) => {
            let left = eval_bool(left, env)?;
            let right = eval_bool(right, env)?;
            Ok(Value::Bool(left || right))
        }
        CoreExpr::Not(value) => Ok(Value::Bool(!eval_bool(value, env)?)),
        CoreExpr::If(condition, then_branch, else_branch) => {
            if eval_bool(condition, env)? {
                eval_expr(then_branch, env)
            } else {
                eval_expr(else_branch, env)
            }
        }
        CoreExpr::Let(name, value, body) => {
            let value = eval_expr(value, env)?;
            let mut inner = env.clone();
            inner.insert(name.clone(), value);
            eval_expr(body, &inner)
        }
    }
}

fn eval_int(expression: &CoreExpr, env: &BTreeMap<String, Value>) -> Result<i128, String> {
    match eval_expr(expression, env)? {
        Value::Int(value) => Ok(value),
        Value::Bool(_) => Err("expected an integer".to_owned()),
    }
}

fn eval_bool(expression: &CoreExpr, env: &BTreeMap<String, Value>) -> Result<bool, String> {
    match eval_expr(expression, env)? {
        Value::Bool(value) => Ok(value),
        Value::Int(_) => Err("expected a boolean".to_owned()),
    }
}

/// Evaluate bytecode.
pub fn eval_bytecode(code: &[Op], env: &BTreeMap<String, Value>) -> Result<Value, String> {
    let mut scopes = vec![env.clone()];
    let mut stack = Vec::new();
    let mut pc = 0;
    let mut steps = 0;
    loop {
        steps += 1;
        if steps > 1_000_000 {
            return Err("bytecode step limit exceeded".to_owned());
        }
        let Some(op) = code.get(pc) else {
            return Err(format!("program counter {pc} out of bounds"));
        };
        match op {
            Op::PushInt(value) => {
                stack.push(Value::Int(*value));
                pc += 1;
            }
            Op::PushBool(value) => {
                stack.push(Value::Bool(*value));
                pc += 1;
            }
            Op::LoadVar(name) => {
                let Some(value) = scopes.iter().rev().find_map(|scope| scope.get(name)) else {
                    return Err(format!("unbound bytecode variable {name}"));
                };
                stack.push(value.clone());
                pc += 1;
            }
            Op::StoreVar(name) => {
                let Some(value) = stack.pop() else {
                    return Err("bytecode stack underflow".to_owned());
                };
                let Some(scope) = scopes.last_mut() else {
                    return Err("bytecode scope underflow".to_owned());
                };
                scope.insert(name.clone(), value);
                pc += 1;
            }
            Op::EnterScope => {
                scopes.push(BTreeMap::new());
                pc += 1;
            }
            Op::ExitScope => {
                if scopes.len() <= 1 {
                    return Err("bytecode scope underflow".to_owned());
                }
                scopes.pop();
                pc += 1;
            }
            Op::Add | Op::Sub | Op::Mul => {
                let Some(right) = stack.pop() else {
                    return Err("bytecode stack underflow".to_owned());
                };
                let Some(left) = stack.pop() else {
                    return Err("bytecode stack underflow".to_owned());
                };
                let (Value::Int(left), Value::Int(right)) = (left, right) else {
                    return Err("bytecode arithmetic on non-integers".to_owned());
                };
                let value = match op {
                    Op::Add => left.checked_add(right),
                    Op::Sub => left.checked_sub(right),
                    Op::Mul => left.checked_mul(right),
                    _ => None,
                }
                .ok_or_else(|| "integer overflow".to_owned())?;
                stack.push(Value::Int(value));
                pc += 1;
            }
            Op::Neg => {
                let Some(Value::Int(value)) = stack.pop() else {
                    return Err("bytecode negation on a non-integer".to_owned());
                };
                let value = value.checked_neg().ok_or_else(|| "integer overflow".to_owned())?;
                stack.push(Value::Int(value));
                pc += 1;
            }
            Op::Eq => {
                let Some(right) = stack.pop() else {
                    return Err("bytecode stack underflow".to_owned());
                };
                let Some(left) = stack.pop() else {
                    return Err("bytecode stack underflow".to_owned());
                };
                let value = match (left, right) {
                    (Value::Int(a), Value::Int(b)) => a == b,
                    (Value::Bool(a), Value::Bool(b)) => a == b,
                    _ => return Err("bytecode equality on different types".to_owned()),
                };
                stack.push(Value::Bool(value));
                pc += 1;
            }
            Op::Lt | Op::Le => {
                let Some(right) = stack.pop() else {
                    return Err("bytecode stack underflow".to_owned());
                };
                let Some(left) = stack.pop() else {
                    return Err("bytecode stack underflow".to_owned());
                };
                let (Value::Int(left), Value::Int(right)) = (left, right) else {
                    return Err("bytecode comparison on non-integers".to_owned());
                };
                let value = if matches!(op, Op::Lt) { left < right } else { left <= right };
                stack.push(Value::Bool(value));
                pc += 1;
            }
            Op::And | Op::Or => {
                let Some(right) = stack.pop() else {
                    return Err("bytecode stack underflow".to_owned());
                };
                let Some(left) = stack.pop() else {
                    return Err("bytecode stack underflow".to_owned());
                };
                let (Value::Bool(left), Value::Bool(right)) = (left, right) else {
                    return Err("bytecode boolean operation on non-booleans".to_owned());
                };
                let value = if matches!(op, Op::And) { left && right } else { left || right };
                stack.push(Value::Bool(value));
                pc += 1;
            }
            Op::Not => {
                let Some(Value::Bool(value)) = stack.pop() else {
                    return Err("bytecode negation on a non-boolean".to_owned());
                };
                stack.push(Value::Bool(!value));
                pc += 1;
            }
            Op::JumpIfFalse(target) => {
                let Some(Value::Bool(value)) = stack.pop() else {
                    return Err("bytecode jump condition is not a boolean".to_owned());
                };
                pc = if value { pc + 1 } else { *target };
            }
            Op::Jump(target) => {
                pc = *target;
            }
            Op::Halt => {
                if stack.len() != 1 {
                    return Err("bytecode halted with a non-singleton stack".to_owned());
                }
                let Some(value) = stack.pop() else {
                    return Err("bytecode halted with an empty stack".to_owned());
                };
                return Ok(value);
            }
        }
    }
}

/// Run a core program directly.
pub fn run_program(program: &CoreProgram, env: &BTreeMap<String, Value>) -> Result<Value, String> {
    eval_expr(&program.body, env)
}

/// Run a core program through its compiled bytecode.
pub fn run_compiled(program: &CoreProgram, env: &BTreeMap<String, Value>) -> Result<Value, String> {
    eval_bytecode(&compile(&program.body), env)
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum SymVal {
    Int(NumExpr),
    Bool(BoolExpr),
}

#[derive(Clone, Debug, Default)]
struct SymEnv {
    nums: BTreeMap<String, NumExpr>,
    bools: BTreeMap<String, BoolExpr>,
}

impl SymEnv {
    fn from_params(params: &[(String, CoreType)]) -> SymEnv {
        let mut env = SymEnv::default();
        for (name, ty) in params {
            match ty {
                CoreType::Int => {
                    env.nums.insert(name.clone(), NumExpr::Var(name.clone()));
                }
                CoreType::Bool => {
                    env.bools.insert(name.clone(), BoolExpr::Var(name.clone()));
                }
            }
        }
        env
    }

    fn get(&self, name: &str) -> Option<SymVal> {
        if let Some(value) = self.nums.get(name) {
            Some(SymVal::Int(value.clone()))
        } else {
            self.bools.get(name).map(|value| SymVal::Bool(value.clone()))
        }
    }

    fn insert(&mut self, name: &str, value: SymVal) {
        match value {
            SymVal::Int(number) => {
                self.nums.insert(name.to_owned(), number);
                self.bools.remove(name);
            }
            SymVal::Bool(boolean) => {
                self.bools.insert(name.to_owned(), boolean);
                self.nums.remove(name);
            }
        }
    }
}

fn sym_eval(
    expression: &CoreExpr,
    env: &SymEnv,
    path: Vec<Formula>,
) -> Result<Vec<(Vec<Formula>, SymVal)>, String> {
    match expression {
        CoreExpr::Int(value) => Ok(vec![(path, SymVal::Int(NumExpr::Const(*value)))]),
        CoreExpr::Bool(value) => {
            Ok(vec![(path, SymVal::Bool(if *value { BoolExpr::True } else { BoolExpr::False }))])
        }
        CoreExpr::Var(name) => env
            .get(name)
            .map(|value| vec![(path, value)])
            .ok_or_else(|| format!("unbound symbolic variable {name}")),
        CoreExpr::Add(left, right) => {
            sym_eval_binary(left, right, env, path, |left, right| match (left, right) {
                (SymVal::Int(a), SymVal::Int(b)) => Ok(SymVal::Int(NumExpr::add(a, b))),
                _ => Err("addition on non-integers".to_owned()),
            })
        }
        CoreExpr::Sub(left, right) => {
            sym_eval_binary(left, right, env, path, |left, right| match (left, right) {
                (SymVal::Int(a), SymVal::Int(b)) => Ok(SymVal::Int(NumExpr::sub(a, b))),
                _ => Err("subtraction on non-integers".to_owned()),
            })
        }
        CoreExpr::Mul(left, right) => {
            sym_eval_binary(left, right, env, path, |left, right| match (left, right) {
                (SymVal::Int(a), SymVal::Int(b)) => Ok(SymVal::Int(NumExpr::mul(a, b))),
                _ => Err("multiplication on non-integers".to_owned()),
            })
        }
        CoreExpr::Neg(value) => {
            let values = sym_eval(value, env, path)?;
            let mut out = Vec::new();
            for (path, value) in values {
                let SymVal::Int(number) = value else {
                    return Err("negation on a non-integer".to_owned());
                };
                out.push((path, SymVal::Int(NumExpr::neg(number))));
            }
            Ok(out)
        }
        CoreExpr::Eq(left, right) => {
            sym_eval_binary(left, right, env, path, |left, right| match (left, right) {
                (SymVal::Int(a), SymVal::Int(b)) => {
                    Ok(SymVal::Bool(BoolExpr::compare(CmpOp::Eq, a, b)))
                }
                (SymVal::Bool(a), SymVal::Bool(b)) => Ok(SymVal::Bool(BoolExpr::iff(a, b))),
                _ => Err("equality on different types".to_owned()),
            })
        }
        CoreExpr::Lt(left, right) => {
            sym_eval_binary(left, right, env, path, |left, right| match (left, right) {
                (SymVal::Int(a), SymVal::Int(b)) => {
                    Ok(SymVal::Bool(BoolExpr::compare(CmpOp::Lt, a, b)))
                }
                _ => Err("comparison on non-integers".to_owned()),
            })
        }
        CoreExpr::Le(left, right) => {
            sym_eval_binary(left, right, env, path, |left, right| match (left, right) {
                (SymVal::Int(a), SymVal::Int(b)) => {
                    Ok(SymVal::Bool(BoolExpr::compare(CmpOp::Le, a, b)))
                }
                _ => Err("comparison on non-integers".to_owned()),
            })
        }
        CoreExpr::And(left, right) => {
            sym_eval_binary(left, right, env, path, |left, right| match (left, right) {
                (SymVal::Bool(a), SymVal::Bool(b)) => Ok(SymVal::Bool(BoolExpr::and(a, b))),
                _ => Err("conjunction on non-booleans".to_owned()),
            })
        }
        CoreExpr::Or(left, right) => {
            sym_eval_binary(left, right, env, path, |left, right| match (left, right) {
                (SymVal::Bool(a), SymVal::Bool(b)) => Ok(SymVal::Bool(BoolExpr::or(a, b))),
                _ => Err("disjunction on non-booleans".to_owned()),
            })
        }
        CoreExpr::Not(value) => {
            let values = sym_eval(value, env, path)?;
            let mut out = Vec::new();
            for (path, value) in values {
                let SymVal::Bool(boolean) = value else {
                    return Err("negation on a non-boolean".to_owned());
                };
                out.push((path, SymVal::Bool(BoolExpr::not(boolean))));
            }
            Ok(out)
        }
        CoreExpr::If(condition, then_branch, else_branch) => {
            let condition_paths = sym_eval(condition, env, path)?;
            let mut out = Vec::new();
            for (condition_path, condition_value) in condition_paths {
                let SymVal::Bool(condition_bool) = condition_value else {
                    return Err("if condition is not a boolean".to_owned());
                };
                let condition_formula = condition_bool.to_formula()?;
                let mut then_path = condition_path.clone();
                then_path.push(condition_formula.clone());
                let then_paths = sym_eval(then_branch, env, then_path)?;
                let mut else_path = condition_path;
                else_path.push(Formula::not(condition_formula));
                let else_paths = sym_eval(else_branch, env, else_path)?;
                out.extend(then_paths);
                out.extend(else_paths);
            }
            let mut expected = None;
            for (_, value) in &out {
                let is_int = matches!(value, SymVal::Int(_));
                if let Some(expected) = expected {
                    if expected != is_int {
                        return Err("if branches have different types".to_owned());
                    }
                } else {
                    expected = Some(is_int);
                }
            }
            Ok(out)
        }
        CoreExpr::Let(name, value, body) => {
            let value_paths = sym_eval(value, env, path)?;
            let mut out = Vec::new();
            for (value_path, value_value) in value_paths {
                let mut inner = env.clone();
                inner.insert(name, value_value);
                out.extend(sym_eval(body, &inner, value_path)?);
            }
            Ok(out)
        }
    }
}

fn sym_eval_binary<F>(
    left: &CoreExpr,
    right: &CoreExpr,
    env: &SymEnv,
    path: Vec<Formula>,
    combine: F,
) -> Result<Vec<(Vec<Formula>, SymVal)>, String>
where
    F: Fn(SymVal, SymVal) -> Result<SymVal, String>,
{
    let left_paths = sym_eval(left, env, path)?;
    let mut out = Vec::new();
    for (left_path, left_value) in left_paths {
        let right_paths = sym_eval(right, env, left_path)?;
        for (right_path, right_value) in right_paths {
            out.push((right_path, combine(left_value.clone(), right_value)?));
        }
    }
    Ok(out)
}

fn sym_eval_bytecode(code: &[Op], env: &SymEnv) -> Result<Vec<(Vec<Formula>, SymVal)>, String> {
    sym_exec(code, 0, Vec::new(), vec![env.clone()], Vec::new(), 10_000)
}

fn sym_exec(
    code: &[Op],
    pc: usize,
    mut stack: Vec<SymVal>,
    mut scopes: Vec<SymEnv>,
    path: Vec<Formula>,
    steps: usize,
) -> Result<Vec<(Vec<Formula>, SymVal)>, String> {
    if steps == 0 {
        return Err("symbolic execution step limit exceeded".to_owned());
    }
    let Some(op) = code.get(pc) else {
        return Err(format!("symbolic program counter {pc} out of bounds"));
    };
    match op {
        Op::PushInt(value) => {
            stack.push(SymVal::Int(NumExpr::Const(*value)));
            sym_exec(code, pc + 1, stack, scopes, path, steps - 1)
        }
        Op::PushBool(value) => {
            stack.push(SymVal::Bool(if *value { BoolExpr::True } else { BoolExpr::False }));
            sym_exec(code, pc + 1, stack, scopes, path, steps - 1)
        }
        Op::LoadVar(name) => {
            let Some(value) = scopes.iter().rev().find_map(|scope| scope.get(name)) else {
                return Err(format!("unbound symbolic bytecode variable {name}"));
            };
            stack.push(value);
            sym_exec(code, pc + 1, stack, scopes, path, steps - 1)
        }
        Op::StoreVar(name) => {
            let Some(value) = stack.pop() else {
                return Err("symbolic bytecode stack underflow".to_owned());
            };
            let Some(scope) = scopes.last_mut() else {
                return Err("symbolic bytecode scope underflow".to_owned());
            };
            scope.insert(name, value);
            sym_exec(code, pc + 1, stack, scopes, path, steps - 1)
        }
        Op::EnterScope => {
            scopes.push(SymEnv::default());
            sym_exec(code, pc + 1, stack, scopes, path, steps - 1)
        }
        Op::ExitScope => {
            if scopes.len() <= 1 {
                return Err("symbolic bytecode scope underflow".to_owned());
            }
            scopes.pop();
            sym_exec(code, pc + 1, stack, scopes, path, steps - 1)
        }
        Op::Add | Op::Sub | Op::Mul => {
            let Some(right) = stack.pop() else {
                return Err("symbolic bytecode stack underflow".to_owned());
            };
            let Some(left) = stack.pop() else {
                return Err("symbolic bytecode stack underflow".to_owned());
            };
            let (SymVal::Int(left), SymVal::Int(right)) = (left, right) else {
                return Err("symbolic bytecode arithmetic on non-integers".to_owned());
            };
            let value = match op {
                Op::Add => NumExpr::add(left, right),
                Op::Sub => NumExpr::sub(left, right),
                Op::Mul => NumExpr::mul(left, right),
                _ => return Err("unexpected arithmetic opcode".to_owned()),
            };
            stack.push(SymVal::Int(value));
            sym_exec(code, pc + 1, stack, scopes, path, steps - 1)
        }
        Op::Neg => {
            let Some(SymVal::Int(value)) = stack.pop() else {
                return Err("symbolic bytecode negation on a non-integer".to_owned());
            };
            stack.push(SymVal::Int(NumExpr::neg(value)));
            sym_exec(code, pc + 1, stack, scopes, path, steps - 1)
        }
        Op::Eq => {
            let Some(right) = stack.pop() else {
                return Err("symbolic bytecode stack underflow".to_owned());
            };
            let Some(left) = stack.pop() else {
                return Err("symbolic bytecode stack underflow".to_owned());
            };
            let value = match (left, right) {
                (SymVal::Int(a), SymVal::Int(b)) => {
                    SymVal::Bool(BoolExpr::compare(CmpOp::Eq, a, b))
                }
                (SymVal::Bool(a), SymVal::Bool(b)) => SymVal::Bool(BoolExpr::iff(a, b)),
                _ => return Err("symbolic bytecode equality on different types".to_owned()),
            };
            stack.push(value);
            sym_exec(code, pc + 1, stack, scopes, path, steps - 1)
        }
        Op::Lt | Op::Le => {
            let Some(right) = stack.pop() else {
                return Err("symbolic bytecode stack underflow".to_owned());
            };
            let Some(left) = stack.pop() else {
                return Err("symbolic bytecode stack underflow".to_owned());
            };
            let (SymVal::Int(left), SymVal::Int(right)) = (left, right) else {
                return Err("symbolic bytecode comparison on non-integers".to_owned());
            };
            let op = if matches!(op, Op::Lt) { CmpOp::Lt } else { CmpOp::Le };
            stack.push(SymVal::Bool(BoolExpr::compare(op, left, right)));
            sym_exec(code, pc + 1, stack, scopes, path, steps - 1)
        }
        Op::And | Op::Or => {
            let Some(right) = stack.pop() else {
                return Err("symbolic bytecode stack underflow".to_owned());
            };
            let Some(left) = stack.pop() else {
                return Err("symbolic bytecode stack underflow".to_owned());
            };
            let (SymVal::Bool(left), SymVal::Bool(right)) = (left, right) else {
                return Err("symbolic bytecode boolean operation on non-booleans".to_owned());
            };
            let value = if matches!(op, Op::And) {
                BoolExpr::and(left, right)
            } else {
                BoolExpr::or(left, right)
            };
            stack.push(SymVal::Bool(value));
            sym_exec(code, pc + 1, stack, scopes, path, steps - 1)
        }
        Op::Not => {
            let Some(SymVal::Bool(value)) = stack.pop() else {
                return Err("symbolic bytecode negation on a non-boolean".to_owned());
            };
            stack.push(SymVal::Bool(BoolExpr::not(value)));
            sym_exec(code, pc + 1, stack, scopes, path, steps - 1)
        }
        Op::JumpIfFalse(target) => {
            let Some(SymVal::Bool(condition)) = stack.pop() else {
                return Err("symbolic bytecode jump condition is not a boolean".to_owned());
            };
            let condition_formula = condition.to_formula()?;
            let mut true_path = path.clone();
            true_path.push(condition_formula.clone());
            let true_results =
                sym_exec(code, pc + 1, stack.clone(), scopes.clone(), true_path, steps - 1)?;
            let mut false_path = path;
            false_path.push(Formula::not(condition_formula));
            let false_results = sym_exec(code, *target, stack, scopes, false_path, steps - 1)?;
            let mut out = true_results;
            out.extend(false_results);
            Ok(out)
        }
        Op::Jump(target) => sym_exec(code, *target, stack, scopes, path, steps - 1),
        Op::Halt => {
            if stack.len() != 1 {
                return Err("symbolic bytecode halted with a non-singleton stack".to_owned());
            }
            let Some(value) = stack.pop() else {
                return Err("symbolic bytecode halted with an empty stack".to_owned());
            };
            Ok(vec![(path, value)])
        }
    }
}

/// A checked translation-validation path.
#[derive(Clone, Debug)]
pub struct PathProof {
    pub path: Vec<Formula>,
    pub goal: Formula,
    pub proof: Proof,
}

/// The result of translation validation.
#[derive(Clone, Debug)]
pub struct TranslationReport {
    pub code: Vec<Op>,
    pub paths: Vec<PathProof>,
}

/// Prove that the compiled bytecode agrees with the core expression.
pub fn translation_validation(program: &CoreProgram) -> Result<TranslationReport, String> {
    let env = SymEnv::from_params(&program.params);
    let source_paths = sym_eval(&program.body, &env, Vec::new())?;
    let code = compile(&program.body);
    let bytecode_paths = sym_eval_bytecode(&code, &env)?;
    if source_paths.len() != bytecode_paths.len() {
        return Err(format!(
            "path count mismatch: source has {}, bytecode has {}",
            source_paths.len(),
            bytecode_paths.len()
        ));
    }
    let mut paths = Vec::new();
    for (source_path, source_value) in &source_paths {
        let Some((_, bytecode_value)) = bytecode_paths.iter().find(|(path, _)| path == source_path)
        else {
            return Err("bytecode path does not match a source path".to_owned());
        };
        let goal = match (source_value, bytecode_value) {
            (SymVal::Int(left), SymVal::Int(right)) => {
                BoolExpr::compare(CmpOp::Eq, left.clone(), right.clone()).to_formula()?
            }
            (SymVal::Bool(left), SymVal::Bool(right)) => {
                Formula::iff(left.to_formula()?, right.to_formula()?)
            }
            _ => return Err("source and bytecode values have different types".to_owned()),
        };
        let proof =
            prove(source_path, &goal).ok_or_else(|| format!("no translation proof for {goal}"))?;
        let checked = check(source_path, &proof)
            .map_err(|error| format!("translation proof rejected: {error}"))?;
        if checked != goal {
            return Err("translation proof proved a different goal".to_owned());
        }
        paths.push(PathProof { path: source_path.clone(), goal, proof });
    }
    for (bytecode_path, _) in &bytecode_paths {
        if !source_paths.iter().any(|(path, _)| path == bytecode_path) {
            return Err("source path does not match a bytecode path".to_owned());
        }
    }
    Ok(TranslationReport { code, paths })
}

/// Why a function could not be checked by the core pipeline.
#[derive(Clone, Debug)]
pub enum CoreError {
    Unsupported(String),
    Failed(String),
}

impl fmt::Display for CoreError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CoreError::Unsupported(message) => write!(f, "unsupported: {message}"),
            CoreError::Failed(message) => write!(f, "failed: {message}"),
        }
    }
}

/// The core-pipeline report for one function.
#[derive(Clone, Debug, Serialize)]
pub struct CoreReport {
    pub function: String,
    pub code_len: usize,
    pub paths: usize,
    pub verified: bool,
}

/// Lower a function to the core subset and prove its bytecode correct.
pub fn verify_function_core(function: &Function) -> Result<CoreReport, CoreError> {
    let program = from_function(function)?;
    let report = translation_validation(&program).map_err(CoreError::Failed)?;
    Ok(CoreReport {
        function: function.name.clone(),
        code_len: report.code.len(),
        paths: report.paths.len(),
        verified: true,
    })
}

/// Lower a function to the core subset.
pub fn from_function(function: &Function) -> Result<CoreProgram, CoreError> {
    let return_type = match function.return_type {
        Type::Number => CoreType::Int,
        Type::Boolean => CoreType::Bool,
        Type::Void => {
            return Err(CoreError::Unsupported(
                "void functions are not in the core subset".to_owned(),
            ));
        }
        Type::NumberArray => {
            return Err(CoreError::Unsupported("arrays are not in the core subset".to_owned()));
        }
        Type::StringArray => {
            return Err(CoreError::Unsupported(
                "string arrays are not in the core subset".to_owned(),
            ));
        }
        Type::BooleanArray => {
            return Err(CoreError::Unsupported(
                "boolean arrays are not in the core subset".to_owned(),
            ));
        }
        Type::Record => {
            return Err(CoreError::Unsupported("records are not in the core subset".to_owned()));
        }
        Type::String => {
            return Err(CoreError::Unsupported("strings are not in the core subset".to_owned()));
        }
    };
    let mut params = Vec::new();
    let mut env = BTreeMap::new();
    for param in &function.params {
        if param.default.is_some() {
            return Err(CoreError::Unsupported(
                "default parameters are not in the core subset".to_owned(),
            ));
        }
        let ty = match param.ty {
            Type::Number => CoreType::Int,
            Type::Boolean => CoreType::Bool,
            Type::Void => {
                return Err(CoreError::Unsupported(
                    "void parameters are not in the core subset".to_owned(),
                ));
            }
            Type::NumberArray => {
                return Err(CoreError::Unsupported("arrays are not in the core subset".to_owned()));
            }
            Type::StringArray => {
                return Err(CoreError::Unsupported(
                    "string arrays are not in the core subset".to_owned(),
                ));
            }
            Type::BooleanArray => {
                return Err(CoreError::Unsupported(
                    "boolean arrays are not in the core subset".to_owned(),
                ));
            }
            Type::Record => {
                return Err(CoreError::Unsupported(
                    "records are not in the core subset".to_owned(),
                ));
            }
            Type::String => {
                return Err(CoreError::Unsupported(
                    "strings are not in the core subset".to_owned(),
                ));
            }
        };
        params.push((param.name.clone(), ty));
        env.insert(param.name.clone(), ty);
    }
    let body = lower_stmts_to_core(&function.body, &env)?;
    let body_type = body.ty(&env).map_err(CoreError::Failed)?;
    if body_type != return_type {
        return Err(CoreError::Failed(format!(
            "core body type mismatch: expected {return_type:?}, got {body_type:?}"
        )));
    }
    Ok(CoreProgram { params, body })
}

fn lower_stmts_to_core(
    stmts: &[Stmt],
    env: &BTreeMap<String, CoreType>,
) -> Result<CoreExpr, CoreError> {
    let Some(first) = stmts.first() else {
        return Err(CoreError::Failed("missing return".to_owned()));
    };
    match first {
        Stmt::Let { name, value, .. } => {
            let value = lower_expr_to_core(value)?;
            let value_type = value.ty(env).map_err(CoreError::Failed)?;
            let mut inner = env.clone();
            inner.insert(name.clone(), value_type);
            let rest = lower_stmts_to_core(&stmts[1..], &inner)?;
            Ok(CoreExpr::Let(name.clone(), Box::new(value), Box::new(rest)))
        }
        Stmt::If { cond, then_branch, else_branch } => {
            if stmts.len() != 1 {
                return Err(CoreError::Unsupported(
                    "statements after if are not supported in the core subset".to_owned(),
                ));
            }
            let cond = lower_bool_to_core(cond)?;
            let then_branch = lower_stmts_to_core(then_branch, env)?;
            let else_branch = lower_stmts_to_core(else_branch, env)?;
            Ok(CoreExpr::If(Box::new(cond), Box::new(then_branch), Box::new(else_branch)))
        }
        Stmt::Return(Some(expression), _) => {
            if stmts.len() != 1 {
                return Err(CoreError::Unsupported(
                    "statements after return are not supported in the core subset".to_owned(),
                ));
            }
            lower_expr_to_core(expression)
        }
        Stmt::Return(None, _) => {
            Err(CoreError::Unsupported("core subset requires a return value".to_owned()))
        }
        Stmt::Block(block) => {
            if stmts.len() != 1 {
                return Err(CoreError::Unsupported(
                    "statements after a block are not supported in the core subset".to_owned(),
                ));
            }
            lower_stmts_to_core(block, env)
        }
        Stmt::Assign { .. }
        | Stmt::AssignIndex { .. }
        | Stmt::AssignDynamicIndex { .. }
        | Stmt::ArrayCopy { .. }
        | Stmt::ArrayPush { .. }
        | Stmt::ArrayPop { .. }
        | Stmt::While { .. }
        | Stmt::ForOfVar { .. }
        | Stmt::Throw(_)
        | Stmt::Try { .. }
        | Stmt::Assert(..)
        | Stmt::Assume(..)
        | Stmt::Expr(_)
        | Stmt::Jump { .. }
        | Stmt::Break
        | Stmt::Continue => {
            Err(CoreError::Unsupported("statement is not in the core subset".to_owned()))
        }
    }
}

fn lower_expr_to_core(expression: &Expr) -> Result<CoreExpr, CoreError> {
    match expression {
        Expr::Await(_) => Err(CoreError::Unsupported("await is not in the core subset".to_owned())),
        Expr::Var(name) => Ok(CoreExpr::Var(name.clone())),
        Expr::Num(number) => lower_num_to_core(number),
        Expr::Bool(boolean) => lower_bool_to_core(boolean),
        Expr::Call { .. } => {
            Err(CoreError::Unsupported("calls are not in the core subset".to_owned()))
        }
        Expr::Array(_) | Expr::BoolArray(_) => {
            Err(CoreError::Unsupported("arrays are not in the core subset".to_owned()))
        }
        Expr::Record(_) | Expr::Field { .. } => {
            Err(CoreError::Unsupported("records are not in the core subset".to_owned()))
        }
        Expr::StringArray(_) | Expr::StringSplit { .. } => {
            Err(CoreError::Unsupported("string arrays are not in the core subset".to_owned()))
        }
        Expr::String(_)
        | Expr::StringConcat { .. }
        | Expr::StringValue(_)
        | Expr::StringArrayIndex { .. } => {
            Err(CoreError::Unsupported("strings are not in the core subset".to_owned()))
        }
        Expr::Index { .. } => {
            Err(CoreError::Unsupported("indexing is not in the core subset".to_owned()))
        }
        Expr::DynamicError(_) | Expr::Error(_) => {
            Err(CoreError::Unsupported("new Error is not in the core subset".to_owned()))
        }
    }
}

fn lower_num_to_core(expression: &NumExpr) -> Result<CoreExpr, CoreError> {
    match expression {
        NumExpr::Await(_) => {
            Err(CoreError::Unsupported("await is not in the core subset".to_owned()))
        }
        NumExpr::Decimal(_) => Err(CoreError::Unsupported("decimal literal".to_owned())),
        NumExpr::Const(value) => Ok(CoreExpr::Int(*value)),
        NumExpr::Var(name) => {
            if matches!(
                name.as_str(),
                "Math.PI"
                    | "Math.E"
                    | "Math.SQRT2"
                    | "Math.SQRT1_2"
                    | "Math.LN2"
                    | "Math.LN10"
                    | "Math.LOG2E"
                    | "Math.LOG10E"
            ) {
                Err(CoreError::Unsupported("Math constants are not in the core subset".to_owned()))
            } else {
                Ok(CoreExpr::Var(name.clone()))
            }
        }
        NumExpr::Add(left, right) => Ok(CoreExpr::Add(
            Box::new(lower_num_to_core(left)?),
            Box::new(lower_num_to_core(right)?),
        )),
        NumExpr::Sub(left, right) => Ok(CoreExpr::Sub(
            Box::new(lower_num_to_core(left)?),
            Box::new(lower_num_to_core(right)?),
        )),
        NumExpr::Mul(left, right) => Ok(CoreExpr::Mul(
            Box::new(lower_num_to_core(left)?),
            Box::new(lower_num_to_core(right)?),
        )),
        NumExpr::Neg(value) => Ok(CoreExpr::Neg(Box::new(lower_num_to_core(value)?))),
        NumExpr::Div { .. } => {
            Err(CoreError::Unsupported("division is not in the core subset".to_owned()))
        }
        NumExpr::Call { .. } => {
            Err(CoreError::Unsupported("calls are not in the core subset".to_owned()))
        }
        NumExpr::Index { .. } | NumExpr::DynamicIndex { .. } | NumExpr::Length { .. } => {
            Err(CoreError::Unsupported("arrays are not in the core subset".to_owned()))
        }
        NumExpr::StringLength(_) | NumExpr::StringMethod { .. } => {
            Err(CoreError::Unsupported("strings are not in the core subset".to_owned()))
        }
        NumExpr::Ite { .. } => {
            Err(CoreError::Unsupported("conditionals are not in the core subset".to_owned()))
        }
    }
}

fn lower_bool_to_core(expression: &BoolExpr) -> Result<CoreExpr, CoreError> {
    match expression {
        BoolExpr::Await(_) => {
            Err(CoreError::Unsupported("await is not in the core subset".to_owned()))
        }
        BoolExpr::True => Ok(CoreExpr::Bool(true)),
        BoolExpr::False => Ok(CoreExpr::Bool(false)),
        BoolExpr::Var(name) => Ok(CoreExpr::Var(name.clone())),
        BoolExpr::Not(value) => Ok(CoreExpr::Not(Box::new(lower_bool_to_core(value)?))),
        BoolExpr::And(left, right) => Ok(CoreExpr::And(
            Box::new(lower_bool_to_core(left)?),
            Box::new(lower_bool_to_core(right)?),
        )),
        BoolExpr::Or(left, right) => Ok(CoreExpr::Or(
            Box::new(lower_bool_to_core(left)?),
            Box::new(lower_bool_to_core(right)?),
        )),
        BoolExpr::Implies(left, right) => Ok(CoreExpr::Or(
            Box::new(CoreExpr::Not(Box::new(lower_bool_to_core(left)?))),
            Box::new(lower_bool_to_core(right)?),
        )),
        BoolExpr::Iff(left, right) => {
            let left = lower_bool_to_core(left)?;
            let right = lower_bool_to_core(right)?;
            let forward = CoreExpr::Or(
                Box::new(CoreExpr::Not(Box::new(left.clone()))),
                Box::new(right.clone()),
            );
            let backward = CoreExpr::Or(Box::new(CoreExpr::Not(Box::new(right))), Box::new(left));
            Ok(CoreExpr::And(Box::new(forward), Box::new(backward)))
        }
        BoolExpr::Compare(op, left, right) => {
            let left = lower_num_to_core(left)?;
            let right = lower_num_to_core(right)?;
            match op {
                CmpOp::Eq => Ok(CoreExpr::Eq(Box::new(left), Box::new(right))),
                CmpOp::Ne => {
                    Ok(CoreExpr::Not(Box::new(CoreExpr::Eq(Box::new(left), Box::new(right)))))
                }
                CmpOp::Lt => Ok(CoreExpr::Lt(Box::new(left), Box::new(right))),
                CmpOp::Le => Ok(CoreExpr::Le(Box::new(left), Box::new(right))),
                CmpOp::Gt => Ok(CoreExpr::Lt(Box::new(right), Box::new(left))),
                CmpOp::Ge => Ok(CoreExpr::Le(Box::new(right), Box::new(left))),
            }
        }
        BoolExpr::Call { .. } => {
            Err(CoreError::Unsupported("calls are not in the core subset".to_owned()))
        }
        BoolExpr::StringEq { .. } | BoolExpr::StringMethod { .. } => {
            Err(CoreError::Unsupported("strings are not in the core subset".to_owned()))
        }
        BoolExpr::ArrayIndex { .. } | BoolExpr::DynamicIndex { .. } => {
            Err(CoreError::Unsupported("arrays are not in the core subset".to_owned()))
        }
        BoolExpr::Ite { .. } => {
            Err(CoreError::Unsupported("conditionals are not in the core subset".to_owned()))
        }
    }
}
