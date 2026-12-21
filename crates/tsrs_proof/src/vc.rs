//! Verification-condition generation and gradual verification.

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};

use crate::core::{CoreError, CoreReport, verify_function_core};
use crate::ir::{BoolExpr, Expr, Function, NumExpr, Program, Stmt, StringExpr, Type};
use crate::kernel::{Formula, Lin, Rat, prove_checked};

/// How much of a program is verified.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    Off,
    Gradual,
    Strict,
}

impl Mode {
    pub fn parse(value: &str) -> Option<Mode> {
        match value {
            "off" => Some(Mode::Off),
            "gradual" => Some(Mode::Gradual),
            "strict" => Some(Mode::Strict),
            _ => None,
        }
    }
}

/// The result of verifying one function.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FunctionStatus {
    Verified,
    Trusted,
    Unverified,
    Failed,
    Unsupported,
}

/// A proof obligation produced by symbolic execution.
#[derive(Clone, Debug)]
pub struct Obligation {
    pub name: String,
    pub context: Vec<Formula>,
    pub goal: Formula,
    pub line: u32,
}

/// A checked obligation, for reports.
#[derive(Clone, Debug)]
pub struct ObligationReport {
    pub name: String,
    pub line: u32,
    pub goal: String,
    pub context: Vec<String>,
    pub proved: bool,
    pub error: Option<String>,
}

/// The verification report for one function.
#[derive(Clone, Debug)]
pub struct FunctionReport {
    pub name: String,
    pub status: FunctionStatus,
    pub obligations: Vec<ObligationReport>,
    pub axioms: Vec<String>,
    pub warnings: Vec<String>,
    pub errors: Vec<String>,
}

/// The verification report for a program.
#[derive(Clone, Debug)]
pub struct ProgramReport {
    pub mode: Mode,
    pub functions: Vec<FunctionReport>,
    pub core: Vec<CoreReport>,
}

impl ProgramReport {
    pub fn verified_count(&self) -> usize {
        self.functions.iter().filter(|function| function.status == FunctionStatus::Verified).count()
    }

    pub fn trusted_count(&self) -> usize {
        self.functions.iter().filter(|function| function.status == FunctionStatus::Trusted).count()
    }

    pub fn unverified_count(&self) -> usize {
        self.functions
            .iter()
            .filter(|function| function.status == FunctionStatus::Unverified)
            .count()
    }

    pub fn failed_count(&self) -> usize {
        self.functions
            .iter()
            .filter(|function| {
                matches!(function.status, FunctionStatus::Failed | FunctionStatus::Unsupported)
            })
            .count()
    }

    pub fn has_failures(&self) -> bool {
        self.failed_count() > 0
    }
}

#[derive(Clone, Debug, Default)]
struct State {
    nums: BTreeMap<String, NumExpr>,
    bools: BTreeMap<String, BoolExpr>,
    arrays: BTreeMap<String, Vec<NumExpr>>,
    string_arrays: BTreeMap<String, Vec<StringExpr>>,
    strings: BTreeMap<String, String>,
    types: BTreeMap<String, Type>,
}

impl State {
    fn insert_num(&mut self, name: String, value: NumExpr) {
        self.types.insert(name.clone(), Type::Number);
        self.nums.insert(name, value);
    }

    fn insert_bool(&mut self, name: String, value: BoolExpr) {
        self.types.insert(name.clone(), Type::Boolean);
        self.bools.insert(name, value);
    }

    fn insert_array(&mut self, name: String, value: Vec<NumExpr>) {
        self.types.insert(name.clone(), Type::NumberArray);
        self.arrays.insert(name, value);
    }

    fn insert_string_array(&mut self, name: String, value: Vec<StringExpr>) {
        self.types.insert(name.clone(), Type::StringArray);
        self.string_arrays.insert(name, value);
    }

    fn insert_string(&mut self, name: String, value: String) {
        self.types.insert(name.clone(), Type::String);
        self.strings.insert(name, value);
    }

    fn array_of(&self, name: &str) -> Option<&Vec<NumExpr>> {
        self.arrays.get(name)
    }

    fn string_array_of(&self, name: &str) -> Option<&Vec<StringExpr>> {
        self.string_arrays.get(name)
    }

    fn string_of(&self, name: &str) -> Option<&String> {
        self.strings.get(name)
    }

    fn type_of(&self, name: &str) -> Option<Type> {
        self.types.get(name).copied()
    }
}

#[derive(Clone, Debug)]
struct Path {
    state: State,
    cond: Vec<Formula>,
    flow: Flow,
    return_value: Option<Expr>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Flow {
    Normal,
    Break,
    Continue,
    Throw(Type),
    Return,
}

enum ForOfSource {
    Number(NumExpr),
    String(String),
}

struct VcContext<'a> {
    program: &'a Program,
    function: &'a Function,
    mode: Mode,
    obligations: Vec<Obligation>,
    axioms: Vec<String>,
    warnings: Vec<String>,
    errors: Vec<String>,
    counter: usize,
    check_panics: bool,
    total: bool,
    never_panics: bool,
    old_nums: BTreeMap<String, NumExpr>,
    old_bools: BTreeMap<String, BoolExpr>,
}

impl<'a> VcContext<'a> {
    fn new(program: &'a Program, function: &'a Function, mode: Mode) -> VcContext<'a> {
        VcContext {
            program,
            function,
            mode,
            obligations: Vec::new(),
            axioms: Vec::new(),
            warnings: Vec::new(),
            errors: Vec::new(),
            counter: 0,
            check_panics: function.total || function.never_panics,
            total: function.total,
            never_panics: function.never_panics,
            old_nums: BTreeMap::new(),
            old_bools: BTreeMap::new(),
        }
    }

    fn fresh(&mut self, prefix: &str) -> String {
        self.counter += 1;
        format!("{prefix}_{}", self.counter)
    }

    fn add_obligation(&mut self, name: &str, context: &[Formula], goal: Formula, line: u32) {
        self.obligations.push(Obligation {
            name: name.to_owned(),
            context: context.to_vec(),
            goal,
            line,
        });
    }

    fn add_axiom(&mut self, axiom: String) {
        self.axioms.push(axiom);
    }

    fn add_warning(&mut self, warning: String) {
        self.warnings.push(warning);
    }
}

/// Verify a whole program.
pub fn verify_program(program: &Program, mode: Mode) -> ProgramReport {
    let mut reports: Vec<FunctionReport> =
        program.functions.iter().map(|function| verify_function(function, program, mode)).collect();
    let mut core_reports = Vec::new();
    if mode != Mode::Off {
        for (index, function) in program.functions.iter().enumerate() {
            if function.trusted {
                continue;
            }
            match verify_function_core(function) {
                Ok(report) => core_reports.push(report),
                Err(CoreError::Unsupported(_)) => {}
                Err(CoreError::Failed(error)) => {
                    reports[index].status = FunctionStatus::Failed;
                    reports[index].errors.push(format!("core: {error}"));
                }
            }
        }
    }
    let calls: Vec<BTreeSet<String>> =
        program.functions.iter().map(|function| collect_calls(&function.body)).collect();
    let mut failed: BTreeSet<String> = reports
        .iter()
        .filter(|report| {
            matches!(report.status, FunctionStatus::Failed | FunctionStatus::Unsupported)
        })
        .map(|report| report.name.clone())
        .collect();
    loop {
        let mut changed = false;
        for (index, report) in reports.iter_mut().enumerate() {
            if report.status != FunctionStatus::Verified {
                continue;
            }
            let Some(dependency) = calls[index].iter().find(|name| failed.contains(*name)) else {
                continue;
            };
            report.status = FunctionStatus::Failed;
            report.errors.push(format!("depends on failed function {dependency}"));
            failed.insert(report.name.clone());
            changed = true;
        }
        if !changed {
            break;
        }
    }
    ProgramReport { mode, functions: reports, core: core_reports }
}

/// Verify one function.
pub fn verify_function(function: &Function, program: &Program, mode: Mode) -> FunctionReport {
    if mode == Mode::Off {
        return FunctionReport {
            name: function.name.clone(),
            status: FunctionStatus::Unverified,
            obligations: Vec::new(),
            axioms: Vec::new(),
            warnings: Vec::new(),
            errors: Vec::new(),
        };
    }
    if function.trusted {
        let mut axioms = Vec::new();
        for requires in &function.requires {
            axioms.push(format!("trusted {} requires: {requires:?}", function.name));
        }
        for ensures in &function.ensures {
            axioms.push(format!("trusted {} ensures: {ensures:?}", function.name));
        }
        return FunctionReport {
            name: function.name.clone(),
            status: FunctionStatus::Trusted,
            obligations: Vec::new(),
            axioms,
            warnings: Vec::new(),
            errors: Vec::new(),
        };
    }
    let has_contracts = !function.requires.is_empty() || !function.ensures.is_empty();
    let declared = function.verified || has_contracts;
    if !declared {
        if mode == Mode::Strict {
            return FunctionReport {
                name: function.name.clone(),
                status: FunctionStatus::Failed,
                obligations: Vec::new(),
                axioms: Vec::new(),
                warnings: Vec::new(),
                errors: vec!["function is not verified or trusted".to_owned()],
            };
        }
        return FunctionReport {
            name: function.name.clone(),
            status: FunctionStatus::Unverified,
            obligations: Vec::new(),
            axioms: Vec::new(),
            warnings: Vec::new(),
            errors: Vec::new(),
        };
    }
    if function.return_type == Type::Void && !function.ensures.is_empty() {
        return FunctionReport {
            name: function.name.clone(),
            status: FunctionStatus::Unsupported,
            obligations: Vec::new(),
            axioms: Vec::new(),
            warnings: Vec::new(),
            errors: vec!["ensures on void functions is not supported".to_owned()],
        };
    }
    let mut ctx = VcContext::new(program, function, mode);
    let mut state = State::default();
    for param in &function.params {
        match param.ty {
            Type::Number => {
                let value = NumExpr::Var(param.name.clone());
                state.insert_num(param.name.clone(), value.clone());
                ctx.old_nums.insert(param.name.clone(), value);
            }
            Type::Boolean => {
                let value = BoolExpr::Var(param.name.clone());
                state.insert_bool(param.name.clone(), value.clone());
                ctx.old_bools.insert(param.name.clone(), value);
            }
            Type::Void => {
                return FunctionReport {
                    name: function.name.clone(),
                    status: FunctionStatus::Unsupported,
                    obligations: Vec::new(),
                    axioms: Vec::new(),
                    warnings: Vec::new(),
                    errors: vec!["void parameters are not supported".to_owned()],
                };
            }
            Type::NumberArray => {
                return FunctionReport {
                    name: function.name.clone(),
                    status: FunctionStatus::Unsupported,
                    obligations: Vec::new(),
                    axioms: Vec::new(),
                    warnings: Vec::new(),
                    errors: vec!["array parameters are not supported".to_owned()],
                };
            }
            Type::StringArray => {
                return FunctionReport {
                    name: function.name.clone(),
                    status: FunctionStatus::Unsupported,
                    obligations: Vec::new(),
                    axioms: Vec::new(),
                    warnings: Vec::new(),
                    errors: vec!["string array parameters are not supported".to_owned()],
                };
            }
            Type::String => {
                return FunctionReport {
                    name: function.name.clone(),
                    status: FunctionStatus::Unsupported,
                    obligations: Vec::new(),
                    axioms: Vec::new(),
                    warnings: Vec::new(),
                    errors: vec!["string parameters are not supported".to_owned()],
                };
            }
        }
    }
    for name in [
        "Math.PI",
        "Math.E",
        "Math.SQRT2",
        "Math.SQRT1_2",
        "Math.LN2",
        "Math.LN10",
        "Math.LOG2E",
        "Math.LOG10E",
    ] {
        state.insert_num(name.to_owned(), NumExpr::Var(name.to_owned()));
    }
    let mut cond = vec![
        Formula::lt(Lin::constant(Rat::from_i128(3)), Lin::var("Math.PI")),
        Formula::lt(Lin::var("Math.PI"), Lin::constant(Rat::from_i128(4))),
        Formula::lt(Lin::constant(Rat::from_i128(2)), Lin::var("Math.E")),
        Formula::lt(Lin::var("Math.E"), Lin::constant(Rat::from_i128(3))),
        Formula::lt(Lin::constant(Rat::from_i128(1)), Lin::var("Math.SQRT2")),
        Formula::lt(Lin::var("Math.SQRT2"), Lin::constant(Rat::from_i128(2))),
        Formula::lt(Lin::constant(Rat::from_i128(0)), Lin::var("Math.SQRT1_2")),
        Formula::lt(Lin::var("Math.SQRT1_2"), Lin::constant(Rat::from_i128(1))),
        Formula::lt(Lin::constant(Rat::from_i128(0)), Lin::var("Math.LN2")),
        Formula::lt(Lin::var("Math.LN2"), Lin::constant(Rat::from_i128(1))),
        Formula::lt(Lin::constant(Rat::from_i128(2)), Lin::var("Math.LN10")),
        Formula::lt(Lin::var("Math.LN10"), Lin::constant(Rat::from_i128(3))),
        Formula::lt(Lin::constant(Rat::from_i128(1)), Lin::var("Math.LOG2E")),
        Formula::lt(Lin::var("Math.LOG2E"), Lin::constant(Rat::from_i128(2))),
        Formula::lt(Lin::constant(Rat::from_i128(0)), Lin::var("Math.LOG10E")),
        Formula::lt(Lin::var("Math.LOG10E"), Lin::constant(Rat::from_i128(1))),
    ];
    for requires in &function.requires {
        match requires.to_formula() {
            Ok(formula) => cond.push(formula),
            Err(error) => {
                return FunctionReport {
                    name: function.name.clone(),
                    status: FunctionStatus::Failed,
                    obligations: Vec::new(),
                    axioms: Vec::new(),
                    warnings: Vec::new(),
                    errors: vec![format!("invalid requires clause: {error}")],
                };
            }
        }
    }
    let initial = vec![Path { state, cond, flow: Flow::Normal, return_value: None }];
    let fallthrough = match process_stmts(&function.body, initial, &mut ctx) {
        Ok(paths) => paths,
        Err(error) => {
            ctx.errors.push(error);
            Vec::new()
        }
    };
    if fallthrough.iter().any(|path| matches!(path.flow, Flow::Break | Flow::Continue)) {
        ctx.errors.push("break/continue outside a loop".to_owned());
    }
    if function.return_type != Type::Void
        && fallthrough.iter().any(|path| path.flow == Flow::Normal)
    {
        ctx.errors.push("missing return on some path".to_owned());
    }
    for path in &fallthrough {
        if path.flow == Flow::Return
            && let Err(error) = add_ensures_obligations(path, &mut ctx)
        {
            ctx.errors.push(error);
        }
    }
    let mut obligation_reports = Vec::new();
    for obligation in &ctx.obligations {
        let result = prove_checked(&obligation.context, &obligation.goal);
        let (proved, error) = match result {
            Ok(_) => (true, None),
            Err(error) => (false, Some(error.to_string())),
        };
        if let Some(error) = &error {
            ctx.errors.push(format!("{}: {error}", obligation.name));
        }
        obligation_reports.push(ObligationReport {
            name: obligation.name.clone(),
            line: obligation.line,
            goal: obligation.goal.to_string(),
            context: obligation.context.iter().map(ToString::to_string).collect(),
            proved,
            error,
        });
    }
    let status =
        if ctx.errors.is_empty() { FunctionStatus::Verified } else { FunctionStatus::Failed };
    FunctionReport {
        name: function.name.clone(),
        status,
        obligations: obligation_reports,
        axioms: ctx.axioms,
        warnings: ctx.warnings,
        errors: ctx.errors,
    }
}

fn add_ensures_obligations(path: &Path, ctx: &mut VcContext<'_>) -> Result<(), String> {
    for ensures in &ctx.function.ensures {
        let mut nums = path.state.nums.clone();
        let mut bools = path.state.bools.clone();
        for (name, value) in &ctx.old_nums {
            nums.insert(format!("old({name})"), value.clone());
        }
        for (name, value) in &ctx.old_bools {
            bools.insert(format!("old({name})"), value.clone());
        }
        if let Some(result) = &path.return_value {
            match result {
                Expr::Num(number) => {
                    nums.insert("result".to_owned(), number.clone());
                }
                Expr::Bool(boolean) => {
                    bools.insert("result".to_owned(), boolean.clone());
                }
                Expr::Await(_) => {
                    return Err("unresolved await in return value".to_owned());
                }
                Expr::Call { .. } => {
                    return Err("unresolved call in return value".to_owned());
                }
                Expr::Var(_) => {
                    return Err("unresolved variable in return value".to_owned());
                }
                Expr::Array(_) => {
                    return Err("array return values are not supported".to_owned());
                }
                Expr::StringArray(_) | Expr::StringSplit { .. } => {
                    return Err("string array return values are not supported".to_owned());
                }
                Expr::StringArrayIndex { .. } => {
                    return Err("unresolved string array index in return value".to_owned());
                }
                Expr::String(_) => {
                    return Err("string return values are not supported".to_owned());
                }
                Expr::StringConcat { .. } => {
                    return Err("unresolved string concatenation in return value".to_owned());
                }
                Expr::StringValue(_) => {
                    return Err("unresolved string expression in return value".to_owned());
                }
                Expr::Index { .. } => {
                    return Err("unresolved index expression in return value".to_owned());
                }
                Expr::Error(_) | Expr::DynamicError(_) => {
                    return Err("new Error cannot be returned".to_owned());
                }
            }
        }
        let formula = ensures.subst(&nums, &bools).to_formula()?;
        ctx.add_obligation("ensures", &path.cond, formula, ctx.function.line);
    }
    Ok(())
}

fn process_stmts(
    stmts: &[Stmt],
    paths: Vec<Path>,
    ctx: &mut VcContext<'_>,
) -> Result<Vec<Path>, String> {
    let mut current = paths;
    let mut finished = Vec::new();
    for stmt in stmts {
        if current.is_empty() {
            break;
        }
        let mut next = Vec::new();
        for path in current {
            if path.flow != Flow::Normal {
                finished.push(path);
                continue;
            }
            process_stmt(stmt, path, ctx, &mut next)?;
        }
        if next.len() > 256 {
            return Err("too many symbolic paths".to_owned());
        }
        current = next;
    }
    finished.extend(current);
    Ok(finished)
}

fn process_stmt(
    stmt: &Stmt,
    mut path: Path,
    ctx: &mut VcContext<'_>,
    out: &mut Vec<Path>,
) -> Result<(), String> {
    match stmt {
        Stmt::Let { name, ty, value } => {
            let state = path.state.clone();
            let (value, actual) = eval_expr(value, &state, &mut path.cond, ctx)?;
            if actual == Type::Void {
                return Err(format!("cannot bind a void value to {name}"));
            }
            if let Some(expected) = ty
                && *expected != actual
            {
                return Err(format!(
                    "type mismatch for {name}: expected {expected:?}, got {actual:?}"
                ));
            }
            if path.state.type_of(name).is_some() {
                return Err(format!("shadowing variable {name} is not supported"));
            }
            let mut next_state = path.state.clone();
            match value {
                Expr::Num(number) => next_state.insert_num(name.clone(), number),
                Expr::Bool(boolean) => next_state.insert_bool(name.clone(), boolean),
                Expr::Array(elements) => {
                    let mut numbers = Vec::with_capacity(elements.len());
                    for element in elements {
                        let Expr::Num(number) = element else {
                            return Err(format!("array elements for {name} must be numbers"));
                        };
                        numbers.push(number);
                    }
                    next_state.insert_array(name.clone(), numbers);
                }
                Expr::StringArray(elements) => {
                    next_state.insert_string_array(name.clone(), elements);
                }
                Expr::StringSplit { .. } => {
                    return Err("unresolved string split in let binding".to_owned());
                }
                Expr::StringArrayIndex { .. } => {
                    return Err("unresolved string array index in let binding".to_owned());
                }
                Expr::String(value) => next_state.insert_string(name.clone(), value),
                Expr::StringConcat { .. } => {
                    return Err("unresolved string concatenation in let binding".to_owned());
                }
                Expr::StringValue(_) => {
                    return Err("unresolved string expression in let binding".to_owned());
                }
                Expr::Index { .. } => {
                    return Err("unresolved index expression in let binding".to_owned());
                }
                Expr::Await(_) => return Err("unresolved await in let binding".to_owned()),
                Expr::Call { .. } => return Err("unresolved call in let binding".to_owned()),
                Expr::Var(_) => return Err("unresolved variable in let binding".to_owned()),
                Expr::Error(_) | Expr::DynamicError(_) => {
                    return Err("new Error cannot be bound to a variable".to_owned());
                }
            }
            out.push(Path {
                state: next_state,
                cond: path.cond,
                flow: Flow::Normal,
                return_value: None,
            });
        }
        Stmt::Assign { name, value } => {
            let state = path.state.clone();
            let (value, ty) = eval_expr(value, &state, &mut path.cond, ctx)?;
            let Some(existing) = path.state.type_of(name) else {
                return Err(format!("assignment to unbound variable {name}"));
            };
            if existing != ty {
                return Err(format!("assignment to {name} changes its type"));
            }
            if existing == Type::NumberArray {
                return Err(format!("array assignment to {name} is not supported"));
            }
            let mut next_state = path.state.clone();
            match value {
                Expr::Num(number) => {
                    next_state.nums.insert(name.clone(), number);
                }
                Expr::Bool(boolean) => {
                    next_state.bools.insert(name.clone(), boolean);
                }
                Expr::Array(_) => {
                    return Err(format!("array assignment to {name} is not supported"));
                }
                Expr::StringArray(elements) => {
                    next_state.insert_string_array(name.clone(), elements);
                }
                Expr::StringSplit { .. } => {
                    return Err("unresolved string split in assignment".to_owned());
                }
                Expr::StringArrayIndex { .. } => {
                    return Err("unresolved string array index in assignment".to_owned());
                }
                Expr::String(value) => {
                    next_state.strings.insert(name.clone(), value);
                }
                Expr::StringConcat { .. } => {
                    return Err("unresolved string concatenation in assignment".to_owned());
                }
                Expr::StringValue(_) => {
                    return Err("unresolved string expression in assignment".to_owned());
                }
                Expr::Index { .. } => {
                    return Err("unresolved index expression in assignment".to_owned());
                }
                Expr::Await(_) => return Err("unresolved await in assignment".to_owned()),
                Expr::Call { .. } => return Err("unresolved call in assignment".to_owned()),
                Expr::Var(_) => return Err("unresolved variable in assignment".to_owned()),
                Expr::Error(_) | Expr::DynamicError(_) => {
                    return Err("new Error cannot be assigned".to_owned());
                }
            }
            out.push(Path {
                state: next_state,
                cond: path.cond,
                flow: Flow::Normal,
                return_value: None,
            });
        }
        Stmt::AssignIndex { name, index, value } => {
            let (name, index) = (&name.value, &index.value);
            let state = path.state.clone();
            let (value, ty) = eval_expr(value, &state, &mut path.cond, ctx)?;
            let Some(existing) = path.state.type_of(name) else {
                return Err(format!("assignment to unbound array {name}"));
            };
            let mut next_state = path.state.clone();
            match existing {
                Type::NumberArray => {
                    if ty != Type::Number {
                        return Err(format!(
                            "array element assignment to {name} requires a number"
                        ));
                    }
                    let Expr::Num(number) = value else {
                        return Err(format!(
                            "array element assignment to {name} requires a number"
                        ));
                    };
                    let Some(array) = path.state.array_of(name) else {
                        return Err(format!("unbound array variable {name}"));
                    };
                    if *index >= array.len() {
                        return Err(format!(
                            "array index {index} out of bounds for {name} (length {})",
                            array.len()
                        ));
                    }
                    if let Some(array) = next_state.arrays.get_mut(name) {
                        array[*index] = number;
                    }
                }
                Type::StringArray => {
                    if ty != Type::String {
                        return Err(format!(
                            "string array element assignment to {name} requires a string"
                        ));
                    }
                    let Expr::String(string) = value else {
                        return Err(format!(
                            "string array element assignment to {name} requires a string"
                        ));
                    };
                    let Some(array) = path.state.string_array_of(name) else {
                        return Err(format!("unbound string array variable {name}"));
                    };
                    if *index >= array.len() {
                        return Err(format!(
                            "string array index {index} out of bounds for {name} (length {})",
                            array.len()
                        ));
                    }
                    if let Some(array) = next_state.string_arrays.get_mut(name) {
                        array[*index] = StringExpr::Const(string);
                    }
                }
                _ => return Err(format!("assignment target {name} is not an array")),
            }
            out.push(Path {
                state: next_state,
                cond: path.cond,
                flow: Flow::Normal,
                return_value: None,
            });
        }
        Stmt::If { cond, then_branch, else_branch } => {
            let state = path.state.clone();
            let condition = eval_bool(cond, &state, &mut path.cond, ctx)?;
            let condition = condition.to_formula()?;
            let outer_names: BTreeSet<String> = path.state.types.keys().cloned().collect();
            // Concrete loop elements and generated break/continue flags can
            // decide the branch outright. Avoid multiplying impossible paths.
            if matches!(condition, Formula::True | Formula::False) {
                let branch = if condition == Formula::True { then_branch } else { else_branch };
                out.extend(restore_scope(process_stmts(branch, vec![path], ctx)?, &outer_names));
                return Ok(());
            }
            let mut then_path = path.clone();
            then_path.cond.push(condition.clone());
            let mut else_path = path;
            else_path.cond.push(Formula::not(condition));
            let then_paths = process_stmts(then_branch, vec![then_path], ctx)?;
            let else_paths = process_stmts(else_branch, vec![else_path], ctx)?;
            out.extend(restore_scope(then_paths, &outer_names));
            out.extend(restore_scope(else_paths, &outer_names));
        }
        Stmt::While { cond, invariant, decreases, body } => {
            let state = path.state.clone();
            let condition = eval_bool(cond, &state, &mut path.cond, ctx)?;
            let condition = condition.to_formula()?;
            let invariant_expr = invariant.clone().unwrap_or(BoolExpr::True);
            let invariant_formula =
                eval_bool(&invariant_expr, &state, &mut path.cond, ctx)?.to_formula()?;
            ctx.add_obligation(
                "loop-entry",
                &path.cond,
                invariant_formula.clone(),
                ctx.function.line,
            );
            let measure_before = if ctx.total {
                let Some(measure) = decreases else {
                    return Err("total loop needs @decreases".to_owned());
                };
                Some(eval_num(measure, &state, &mut path.cond, ctx)?)
            } else {
                None
            };
            if let Some(measure_before) = &measure_before {
                let measure_lin = measure_before.to_lin()?;
                let mut entry_cond = path.cond.clone();
                entry_cond.push(invariant_formula.clone());
                entry_cond.push(condition.clone());
                ctx.add_obligation(
                    "loop-measure-nonnegative",
                    &entry_cond,
                    Formula::le(Lin::zero(), measure_lin),
                    ctx.function.line,
                );
            }
            let outer_names: BTreeSet<String> = path.state.types.keys().cloned().collect();
            let mut body_path = path.clone();
            body_path.cond.push(invariant_formula);
            body_path.cond.push(condition);
            let body_paths = process_stmts(body, vec![body_path], ctx)?;
            let mut break_paths = Vec::new();
            let mut throw_paths = Vec::new();
            let mut return_paths = Vec::new();
            for mut body_path in body_paths {
                if let Flow::Throw(_) = body_path.flow {
                    throw_paths.push(body_path);
                    continue;
                }
                if body_path.flow == Flow::Return {
                    return_paths.push(body_path);
                    continue;
                }
                let body_state = body_path.state.clone();
                let invariant_after =
                    eval_bool(&invariant_expr, &body_state, &mut body_path.cond, ctx)?
                        .to_formula()?;
                ctx.add_obligation(
                    "loop-invariant",
                    &body_path.cond,
                    invariant_after.clone(),
                    ctx.function.line,
                );
                if body_path.flow == Flow::Break {
                    body_path.cond.push(invariant_after);
                    break_paths.push(body_path);
                    continue;
                }
                if let Some(measure_before) = &measure_before {
                    let Some(measure) = decreases else {
                        return Err("total loop needs @decreases".to_owned());
                    };
                    let measure_after = eval_num(measure, &body_state, &mut body_path.cond, ctx)?;
                    let before_lin = measure_before.to_lin()?;
                    let after_lin = measure_after.to_lin()?;
                    ctx.add_obligation(
                        "loop-decreases",
                        &body_path.cond,
                        Formula::lt(after_lin, before_lin),
                        ctx.function.line,
                    );
                }
            }
            let break_paths = restore_scope(break_paths, &outer_names);
            out.extend(restore_scope(throw_paths, &outer_names));
            out.extend(restore_scope(return_paths, &outer_names));
            let assigned = assigned_vars(body);
            let mut havoc_state = path.state.clone();
            for name in assigned {
                let Some(ty) = path.state.type_of(&name) else {
                    continue;
                };
                let fresh = ctx.fresh("loop");
                match ty {
                    Type::Number => havoc_state.insert_num(name, NumExpr::Var(fresh)),
                    Type::Boolean => havoc_state.insert_bool(name, BoolExpr::Var(fresh)),
                    Type::Void => return Err(format!("void variable {name} in loop")),
                    Type::NumberArray => {
                        return Err(format!(
                            "array variable {name} assigned in loop is not supported"
                        ));
                    }
                    Type::StringArray => {
                        return Err(format!(
                            "string array variable {name} assigned in loop is not supported"
                        ));
                    }
                    Type::String => {
                        return Err(format!(
                            "string variable {name} assigned in loop is not supported"
                        ));
                    }
                }
            }
            let mut post_cond = path.cond;
            let invariant_after =
                eval_bool(&invariant_expr, &havoc_state, &mut post_cond, ctx)?.to_formula()?;
            post_cond.push(invariant_after);
            let condition_after =
                eval_bool(cond, &havoc_state, &mut post_cond, ctx)?.to_formula()?;
            post_cond.push(Formula::not(condition_after));
            out.push(Path {
                state: havoc_state,
                cond: post_cond,
                flow: Flow::Normal,
                return_value: None,
            });
            for mut break_path in break_paths {
                break_path.flow = Flow::Normal;
                out.push(break_path);
            }
        }
        Stmt::ForOfVar { name, iterable, done, skip, body, .. } => {
            let iterable = &iterable.value;
            let Some(ty) = path.state.type_of(iterable) else {
                return Err(format!("unbound for-of iterable {iterable}"));
            };
            let sources: Vec<ForOfSource> = match ty {
                Type::NumberArray => {
                    let Some(array) = path.state.array_of(iterable) else {
                        return Err(format!("unbound array variable {iterable}"));
                    };
                    array.iter().cloned().map(ForOfSource::Number).collect()
                }
                Type::StringArray => {
                    let Some(array) = path.state.string_array_of(iterable) else {
                        return Err(format!("unbound string array variable {iterable}"));
                    };
                    array
                        .iter()
                        .map(|value| {
                            eval_string_expr(value, &path.state, &mut path.cond, ctx)
                                .map(ForOfSource::String)
                        })
                        .collect::<Result<_, _>>()?
                }
                Type::String => {
                    let Some(string) = path.state.string_of(iterable) else {
                        return Err(format!("unbound string variable {iterable}"));
                    };
                    string.chars().map(|ch| ForOfSource::String(ch.to_string())).collect()
                }
                other => {
                    return Err(format!(
                        "for-of over {iterable} of type {other:?} is not supported"
                    ));
                }
            };
            let outer_names = path.state.types.keys().cloned().collect();
            let mut current = vec![path];
            let mut finished = Vec::new();
            for source in sources {
                let mut next = Vec::new();
                for mut path in current {
                    if path.flow != Flow::Normal {
                        finished.push(path);
                        continue;
                    }
                    let mut scratch = Vec::new();
                    let done_value =
                        eval_bool(&BoolExpr::Var(done.clone()), &path.state, &mut scratch, ctx)?;
                    if done_value == BoolExpr::True {
                        finished.push(path);
                        continue;
                    }
                    if done_value != BoolExpr::False {
                        let done = done_value.to_formula()?;
                        let mut stopped = path.clone();
                        stopped.cond.push(done.clone());
                        finished.push(stopped);
                        path.cond.push(Formula::not(done));
                    }
                    if path.state.type_of(name).is_some() {
                        return Err(format!("shadowing variable {name} is not supported"));
                    }
                    path.state.insert_bool(skip.clone(), BoolExpr::False);
                    // The snapshot already contains values. Re-evaluating them as
                    // source expressions would look up fresh call results as locals.
                    match &source {
                        ForOfSource::Number(number) => {
                            path.state.insert_num(name.clone(), number.clone());
                        }
                        ForOfSource::String(string) => {
                            path.state.insert_string(name.clone(), string.clone());
                        }
                    }
                    next.extend(restore_scope(process_stmts(body, vec![path], ctx)?, &outer_names));
                }
                if next.len() > 256 {
                    return Err("too many symbolic paths".to_owned());
                }
                current = next;
            }
            finished.extend(current);
            out.extend(finished);
        }
        Stmt::Return(expression) => {
            let state = path.state.clone();
            let (result, result_type) = match expression {
                Some(expression) => {
                    let (value, ty) = eval_expr(expression, &state, &mut path.cond, ctx)?;
                    (Some(value), ty)
                }
                None => (None, Type::Void),
            };
            if result_type != ctx.function.return_type {
                return Err(format!(
                    "return type mismatch: expected {:?}, got {:?}",
                    ctx.function.return_type, result_type
                ));
            }
            if let Some(result) = &result {
                match result {
                    Expr::Num(_) | Expr::Bool(_) => {}
                    Expr::Await(_) => {
                        return Err("unresolved await in return value".to_owned());
                    }
                    Expr::Call { .. } => {
                        return Err("unresolved call in return value".to_owned());
                    }
                    Expr::Var(_) => {
                        return Err("unresolved variable in return value".to_owned());
                    }
                    Expr::Array(_) => {
                        return Err("array return values are not supported".to_owned());
                    }
                    Expr::StringArray(_) | Expr::StringSplit { .. } => {
                        return Err("string array return values are not supported".to_owned());
                    }
                    Expr::StringArrayIndex { .. } => {
                        return Err("unresolved string array index in return value".to_owned());
                    }
                    Expr::String(_) => {
                        return Err("string return values are not supported".to_owned());
                    }
                    Expr::StringConcat { .. } => {
                        return Err("unresolved string concatenation in return value".to_owned());
                    }
                    Expr::StringValue(_) => {
                        return Err("unresolved string expression in return value".to_owned());
                    }
                    Expr::Index { .. } => {
                        return Err("unresolved index expression in return value".to_owned());
                    }
                    Expr::Error(_) | Expr::DynamicError(_) => {
                        return Err("new Error cannot be returned".to_owned());
                    }
                }
            }
            path.flow = Flow::Return;
            path.return_value = result;
            out.push(path);
        }
        Stmt::Throw(expression) => {
            let state = path.state.clone();
            let (_, ty) = eval_expr(expression, &state, &mut path.cond, ctx)?;
            path.flow = Flow::Throw(ty);
            out.push(path);
        }
        Stmt::Try { try_block, catch_param, catch_block, finally_block } => {
            let outer_names: BTreeSet<String> = path.state.types.keys().cloned().collect();
            let try_paths = process_stmts(try_block, vec![path], ctx)?;
            let try_paths = restore_scope(try_paths, &outer_names);
            let mut after_try = Vec::new();
            for mut try_path in try_paths {
                match try_path.flow {
                    Flow::Throw(ty) => {
                        if let Some(catch_block) = catch_block {
                            try_path.flow = Flow::Normal;
                            if let Some(name) = catch_param {
                                if try_path.state.type_of(name).is_some() {
                                    return Err(format!(
                                        "catch parameter {name} shadows an existing variable"
                                    ));
                                }
                                match ty {
                                    Type::Number => {
                                        let fresh = ctx.fresh("catch");
                                        try_path
                                            .state
                                            .insert_num(name.clone(), NumExpr::Var(fresh));
                                    }
                                    Type::Boolean => {
                                        let fresh = ctx.fresh("catch");
                                        try_path
                                            .state
                                            .insert_bool(name.clone(), BoolExpr::Var(fresh));
                                    }
                                    Type::Void
                                    | Type::NumberArray
                                    | Type::StringArray
                                    | Type::String => {}
                                }
                            }
                            let catch_paths = process_stmts(catch_block, vec![try_path], ctx)?;
                            after_try.extend(restore_scope(catch_paths, &outer_names));
                        } else {
                            after_try.push(try_path);
                        }
                    }
                    Flow::Normal | Flow::Break | Flow::Continue | Flow::Return => {
                        after_try.push(try_path);
                    }
                }
            }
            if finally_block.is_empty() {
                out.extend(after_try);
            } else {
                for path in after_try {
                    let original_flow = path.flow;
                    let original_return_value = path.return_value.clone();
                    let mut finally_path = path;
                    finally_path.flow = Flow::Normal;
                    finally_path.return_value = None;
                    let finally_paths = process_stmts(finally_block, vec![finally_path], ctx)?;
                    for mut finally_path in finally_paths {
                        if finally_path.flow == Flow::Normal {
                            finally_path.flow = original_flow;
                            finally_path.return_value.clone_from(&original_return_value);
                        }
                        out.push(finally_path);
                    }
                }
            }
        }
        Stmt::Assert(formula) => {
            let state = path.state.clone();
            let formula = eval_bool(formula, &state, &mut path.cond, ctx)?.to_formula()?;
            ctx.add_obligation("assert", &path.cond, formula.clone(), ctx.function.line);
            path.cond.push(formula);
            out.push(path);
        }
        Stmt::Assume(formula) => {
            let state = path.state.clone();
            let formula = eval_bool(formula, &state, &mut path.cond, ctx)?.to_formula()?;
            ctx.add_axiom(format!("assume: {formula}"));
            path.cond.push(formula);
            out.push(path);
        }
        Stmt::Expr(expression) => {
            let state = path.state.clone();
            let _ = eval_expr(expression, &state, &mut path.cond, ctx)?;
            out.push(path);
        }
        Stmt::Break => {
            path.flow = Flow::Break;
            out.push(path);
        }
        Stmt::Continue => {
            path.flow = Flow::Continue;
            out.push(path);
        }
        Stmt::Block(stmts) => {
            let outer_names: BTreeSet<String> = path.state.types.keys().cloned().collect();
            let paths = process_stmts(stmts, vec![path], ctx)?;
            out.extend(restore_scope(paths, &outer_names));
        }
    }
    Ok(())
}

fn restore_scope(paths: Vec<Path>, outer_names: &BTreeSet<String>) -> Vec<Path> {
    paths
        .into_iter()
        .map(|mut path| {
            path.state.nums.retain(|name, _| outer_names.contains(name));
            path.state.bools.retain(|name, _| outer_names.contains(name));
            path.state.arrays.retain(|name, _| outer_names.contains(name));
            path.state.string_arrays.retain(|name, _| outer_names.contains(name));
            path.state.strings.retain(|name, _| outer_names.contains(name));
            path.state.types.retain(|name, _| outer_names.contains(name));
            path
        })
        .collect()
}

fn eval_expr(
    expression: &Expr,
    state: &State,
    cond: &mut Vec<Formula>,
    ctx: &mut VcContext<'_>,
) -> Result<(Expr, Type), String> {
    eval_expr_inner(expression, false, state, cond, ctx)
}

// Only the direct operand of await may be an async call. The typed
// wrappers preserve this bit, but operands and arguments start afresh.
fn eval_expr_inner(
    expression: &Expr,
    awaited: bool,
    state: &State,
    cond: &mut Vec<Formula>,
    ctx: &mut VcContext<'_>,
) -> Result<(Expr, Type), String> {
    match expression {
        Expr::Await(inner) => eval_expr_inner(inner, true, state, cond, ctx),
        Expr::Var(name) => {
            let Some(ty) = state.type_of(name) else {
                return Err(format!("unbound variable {name}"));
            };
            match ty {
                Type::Number => state
                    .nums
                    .get(name)
                    .cloned()
                    .map(|value| (Expr::Num(value), Type::Number))
                    .ok_or_else(|| format!("unbound numeric variable {name}")),
                Type::Boolean => state
                    .bools
                    .get(name)
                    .cloned()
                    .map(|value| (Expr::Bool(value), Type::Boolean))
                    .ok_or_else(|| format!("unbound boolean variable {name}")),
                Type::NumberArray => Err(format!("array variable {name} used as a value")),
                Type::StringArray => Err(format!("string array variable {name} used as a value")),
                Type::String => state
                    .strings
                    .get(name)
                    .cloned()
                    .map(|value| (Expr::String(value), Type::String))
                    .ok_or_else(|| format!("unbound string variable {name}")),
                Type::Void => Err(format!("void variable {name} used as a value")),
            }
        }
        Expr::Num(number) => {
            let number = eval_num_inner(number, awaited, state, cond, ctx)?;
            Ok((Expr::Num(number), Type::Number))
        }
        Expr::Bool(boolean) => {
            let boolean = eval_bool_inner(boolean, awaited, state, cond, ctx)?;
            Ok((Expr::Bool(boolean), Type::Boolean))
        }
        Expr::Call { name, args } => eval_call(name, args, awaited, state, cond, ctx),
        Expr::Array(elements) => {
            let mut values = Vec::with_capacity(elements.len());
            for element in elements {
                let (value, ty) = eval_expr(element, state, cond, ctx)?;
                if ty != Type::Number {
                    return Err("array elements must be numbers".to_owned());
                }
                let Expr::Num(number) = value else {
                    return Err("array elements must be numbers".to_owned());
                };
                values.push(Expr::Num(number));
            }
            Ok((Expr::Array(values), Type::NumberArray))
        }
        Expr::StringArray(elements) => {
            let mut values = Vec::with_capacity(elements.len());
            for element in elements {
                let value = eval_string_expr(element, state, cond, ctx)?;
                values.push(StringExpr::Const(value));
            }
            Ok((Expr::StringArray(values), Type::StringArray))
        }
        Expr::String(value) => Ok((Expr::String(value.clone()), Type::String)),
        Expr::StringValue(expression) => {
            let value = eval_string_expr(expression, state, cond, ctx)?;
            Ok((Expr::String(value), Type::String))
        }
        Expr::StringConcat { left, right } => {
            let left = eval_string_expr(left, state, cond, ctx)?;
            let right = eval_string_expr(right, state, cond, ctx)?;
            Ok((Expr::String(format!("{left}{right}")), Type::String))
        }
        Expr::StringSplit { object, separator, limit } => {
            let object_value = eval_string_expr(object, state, cond, ctx)?;
            let mut args = Vec::new();
            if let Some(separator) = separator {
                args.push(Expr::StringValue(Box::new(separator.clone())));
            }
            if let Some(limit) = limit {
                args.push(Expr::Num(limit.clone()));
            }
            let (value, ty) = eval_string_method_value(
                &object_value,
                "string expression",
                "split",
                &args,
                state,
                cond,
                ctx,
            )?;
            match (value, ty) {
                (Expr::StringArray(values), Type::StringArray) => {
                    Ok((Expr::StringArray(values), Type::StringArray))
                }
                _ => Err("string method split does not return a string array".to_owned()),
            }
        }
        Expr::StringArrayIndex { array, index } => {
            let index = &index.value;
            let (value, ty) = eval_expr(array, state, cond, ctx)?;
            let Expr::StringArray(values) = value else {
                return Err("string array index target is not a string array".to_owned());
            };
            if ty != Type::StringArray {
                return Err("string array index target is not a string array".to_owned());
            }
            if *index >= values.len() {
                return Err(format!(
                    "string array index {index} out of bounds (length {})",
                    values.len()
                ));
            }
            let value = eval_string_expr(&values[*index], state, cond, ctx)?;
            Ok((Expr::String(value), Type::String))
        }
        Expr::Index { name, index } => {
            let (name, index) = (&name.value, &index.value);
            let Some(ty) = state.type_of(name) else {
                return Err(format!("unbound variable {name}"));
            };
            match ty {
                Type::NumberArray => {
                    let Some(array) = state.array_of(name) else {
                        return Err(format!("unbound array variable {name}"));
                    };
                    if *index >= array.len() {
                        return Err(format!(
                            "array index {index} out of bounds for {name} (length {})",
                            array.len()
                        ));
                    }
                    Ok((Expr::Num(array[*index].clone()), Type::Number))
                }
                Type::String => {
                    let Some(string) = state.string_of(name) else {
                        return Err(format!("unbound string variable {name}"));
                    };
                    if !string.is_ascii() {
                        return Err(format!(
                            "string indexing is only supported for ASCII strings ({name})"
                        ));
                    }
                    let chars: Vec<char> = string.chars().collect();
                    if *index >= chars.len() {
                        return Err(format!(
                            "string index {index} out of bounds for {name} (length {})",
                            chars.len()
                        ));
                    }
                    Ok((Expr::String(chars[*index].to_string()), Type::String))
                }
                Type::StringArray => {
                    let Some(array) = state.string_array_of(name) else {
                        return Err(format!("unbound string array variable {name}"));
                    };
                    if *index >= array.len() {
                        return Err(format!(
                            "string array index {index} out of bounds for {name} (length {})",
                            array.len()
                        ));
                    }
                    let value = eval_string_expr(&array[*index], state, cond, ctx)?;
                    Ok((Expr::String(value), Type::String))
                }
                other => Err(format!("indexing is not supported for {name} of type {other:?}")),
            }
        }
        Expr::DynamicError(expression) => {
            let message = eval_string_expr(expression, state, cond, ctx)?;
            Ok((Expr::Error(message), Type::Void))
        }
        Expr::Error(message) => Ok((Expr::Error(message.clone()), Type::Void)),
    }
}

fn eval_num(
    expression: &NumExpr,
    state: &State,
    cond: &mut Vec<Formula>,
    ctx: &mut VcContext<'_>,
) -> Result<NumExpr, String> {
    eval_num_inner(expression, false, state, cond, ctx)
}

fn eval_num_inner(
    expression: &NumExpr,
    awaited: bool,
    state: &State,
    cond: &mut Vec<Formula>,
    ctx: &mut VcContext<'_>,
) -> Result<NumExpr, String> {
    match expression {
        NumExpr::Await(inner) => eval_num_inner(inner, true, state, cond, ctx),
        NumExpr::Const(value) => Ok(NumExpr::Const(*value)),
        NumExpr::Var(name) => {
            state.nums.get(name).cloned().ok_or_else(|| format!("unbound numeric variable {name}"))
        }
        NumExpr::Add(left, right) => {
            let left = eval_num(left, state, cond, ctx)?;
            let right = eval_num(right, state, cond, ctx)?;
            if let (NumExpr::Const(a), NumExpr::Const(b)) = (&left, &right) {
                return Ok(NumExpr::Const(a + b));
            }
            Ok(NumExpr::add(left, right))
        }
        NumExpr::Sub(left, right) => {
            let left = eval_num(left, state, cond, ctx)?;
            let right = eval_num(right, state, cond, ctx)?;
            if let (NumExpr::Const(a), NumExpr::Const(b)) = (&left, &right) {
                return Ok(NumExpr::Const(a - b));
            }
            Ok(NumExpr::sub(left, right))
        }
        NumExpr::Mul(left, right) => {
            let left = eval_num(left, state, cond, ctx)?;
            let right = eval_num(right, state, cond, ctx)?;
            if let (NumExpr::Const(a), NumExpr::Const(b)) = (&left, &right) {
                return Ok(NumExpr::Const(a * b));
            }
            Ok(NumExpr::mul(left, right))
        }
        NumExpr::Div(left, right) => {
            let left = eval_num(left, state, cond, ctx)?;
            let right = eval_num(right, state, cond, ctx)?;
            if ctx.check_panics {
                let right_lin = right.to_lin()?;
                let nonzero = Formula::or(
                    Formula::lt(right_lin.clone(), Lin::zero()),
                    Formula::lt(Lin::zero(), right_lin),
                );
                ctx.add_obligation("division-by-zero", cond.as_slice(), nonzero, ctx.function.line);
            }
            if let (NumExpr::Const(a), NumExpr::Const(b)) = (&left, &right)
                && *b != 0
            {
                return Ok(NumExpr::Const(a / b));
            }
            Ok(NumExpr::div(left, right))
        }
        NumExpr::Neg(value) => {
            let value = eval_num(value, state, cond, ctx)?;
            if let NumExpr::Const(value) = &value {
                return Ok(NumExpr::Const(-value));
            }
            Ok(NumExpr::neg(value))
        }
        NumExpr::Call { name, args } => {
            let (value, ty) = eval_call(name, args, awaited, state, cond, ctx)?;
            match (value, ty) {
                (Expr::Num(number), Type::Number) => Ok(number),
                _ => Err(format!("function {name} does not return a number")),
            }
        }
        NumExpr::Index { name, index } => {
            let (name, index) = (&name.value, &index.value);
            let Some(array) = state.array_of(name) else {
                return Err(format!("unbound array variable {name}"));
            };
            let Some(element) = array.get(*index) else {
                return Err(format!(
                    "array index {index} out of bounds for {name} (length {})",
                    array.len()
                ));
            };
            Ok(element.clone())
        }
        NumExpr::Length { name } => {
            let name = &name.value;
            if let Some(array) = state.array_of(name) {
                let length =
                    i128::try_from(array.len()).map_err(|_| "array length overflow".to_owned())?;
                return Ok(NumExpr::Const(length));
            }
            if let Some(string) = state.string_of(name) {
                let length = i128::try_from(string.encode_utf16().count())
                    .map_err(|_| "string length overflow".to_owned())?;
                return Ok(NumExpr::Const(length));
            }
            if let Some(array) = state.string_array_of(name) {
                let length = i128::try_from(array.len())
                    .map_err(|_| "string array length overflow".to_owned())?;
                return Ok(NumExpr::Const(length));
            }
            Err(format!("unbound array or string variable {name}"))
        }
        NumExpr::StringLength(expression) => {
            let value = eval_string_expr(expression, state, cond, ctx)?;
            let length = i128::try_from(value.encode_utf16().count())
                .map_err(|_| "string length overflow".to_owned())?;
            Ok(NumExpr::Const(length))
        }
        NumExpr::StringMethod { object, method, args } => {
            let object_value = eval_string_expr(object, state, cond, ctx)?;
            let (value, ty) = eval_string_method_value(
                &object_value,
                "string expression",
                method,
                args,
                state,
                cond,
                ctx,
            )?;
            match (value, ty) {
                (Expr::Num(number), Type::Number) => Ok(number),
                _ => Err(format!("string method {method} does not return a number")),
            }
        }
    }
}

fn eval_bool(
    expression: &BoolExpr,
    state: &State,
    cond: &mut Vec<Formula>,
    ctx: &mut VcContext<'_>,
) -> Result<BoolExpr, String> {
    eval_bool_inner(expression, false, state, cond, ctx)
}

fn eval_bool_inner(
    expression: &BoolExpr,
    awaited: bool,
    state: &State,
    cond: &mut Vec<Formula>,
    ctx: &mut VcContext<'_>,
) -> Result<BoolExpr, String> {
    match expression {
        BoolExpr::Await(inner) => eval_bool_inner(inner, true, state, cond, ctx),
        BoolExpr::True => Ok(BoolExpr::True),
        BoolExpr::False => Ok(BoolExpr::False),
        BoolExpr::Var(name) => {
            state.bools.get(name).cloned().ok_or_else(|| format!("unbound boolean variable {name}"))
        }
        BoolExpr::Not(value) => {
            let value = eval_bool(value, state, cond, ctx)?;
            Ok(BoolExpr::not(value))
        }
        BoolExpr::And(left, right) => {
            let left = eval_bool(left, state, cond, ctx)?;
            let right = eval_bool(right, state, cond, ctx)?;
            Ok(BoolExpr::and(left, right))
        }
        BoolExpr::Or(left, right) => {
            let left = eval_bool(left, state, cond, ctx)?;
            let right = eval_bool(right, state, cond, ctx)?;
            Ok(BoolExpr::or(left, right))
        }
        BoolExpr::Implies(left, right) => {
            let left = eval_bool(left, state, cond, ctx)?;
            let right = eval_bool(right, state, cond, ctx)?;
            Ok(BoolExpr::implies(left, right))
        }
        BoolExpr::Iff(left, right) => {
            let left = eval_bool(left, state, cond, ctx)?;
            let right = eval_bool(right, state, cond, ctx)?;
            Ok(BoolExpr::iff(left, right))
        }
        BoolExpr::Compare(op, left, right) => {
            let left = eval_num(left, state, cond, ctx)?;
            let right = eval_num(right, state, cond, ctx)?;
            Ok(BoolExpr::compare(*op, left, right))
        }
        BoolExpr::StringEq { left, right } => {
            let left = eval_string_expr(left, state, cond, ctx)?;
            let right = eval_string_expr(right, state, cond, ctx)?;
            Ok(if left == right { BoolExpr::True } else { BoolExpr::False })
        }
        BoolExpr::StringMethod { object, method, args } => {
            let object_value = eval_string_expr(object, state, cond, ctx)?;
            let (value, ty) = eval_string_method_value(
                &object_value,
                "string expression",
                method,
                args,
                state,
                cond,
                ctx,
            )?;
            match (value, ty) {
                (Expr::Bool(boolean), Type::Boolean) => Ok(boolean),
                _ => Err(format!("string method {method} does not return a boolean")),
            }
        }
        BoolExpr::Call { name, args } => {
            let (value, ty) = eval_call(name, args, awaited, state, cond, ctx)?;
            match (value, ty) {
                (Expr::Bool(boolean), Type::Boolean) => Ok(boolean),
                _ => Err(format!("function {name} does not return a boolean")),
            }
        }
    }
}

fn eval_string_expr(
    expression: &StringExpr,
    state: &State,
    cond: &mut Vec<Formula>,
    ctx: &mut VcContext<'_>,
) -> Result<String, String> {
    match expression {
        StringExpr::Await(inner) => eval_string_expr(inner, state, cond, ctx),
        StringExpr::Const(value) => Ok(value.clone()),
        StringExpr::Var(name) => {
            state.string_of(name).cloned().ok_or_else(|| format!("unbound string variable {name}"))
        }
        StringExpr::Concat(left, right) => {
            let left = eval_string_expr(left, state, cond, ctx)?;
            let right = eval_string_expr(right, state, cond, ctx)?;
            Ok(format!("{left}{right}"))
        }
        StringExpr::Index { name, index } => {
            let (name, index) = (&name.value, &index.value);
            if state.type_of(name) == Some(Type::StringArray) {
                let Some(array) = state.string_array_of(name) else {
                    return Err(format!("unbound string array variable {name}"));
                };
                if *index >= array.len() {
                    return Err(format!(
                        "string array index {index} out of bounds for {name} (length {})",
                        array.len()
                    ));
                }
                return eval_string_expr(&array[*index], state, cond, ctx);
            }
            let Some(string) = state.string_of(name) else {
                return Err(format!("unbound string variable {name}"));
            };
            if !string.is_ascii() {
                return Err(format!(
                    "string indexing is only supported for ASCII strings ({name})"
                ));
            }
            let chars: Vec<char> = string.chars().collect();
            if *index >= chars.len() {
                return Err(format!(
                    "string index {index} out of bounds for {name} (length {})",
                    chars.len()
                ));
            }
            Ok(chars[*index].to_string())
        }
        StringExpr::ArrayIndex { array, index } => {
            let index = &index.value;
            let values = eval_string_array_expr(array, state, cond, ctx)?;
            if *index >= values.len() {
                return Err(format!(
                    "string array index {index} out of bounds (length {})",
                    values.len()
                ));
            }
            eval_string_expr(&values[*index], state, cond, ctx)
        }
        StringExpr::Method { object, method, args } => {
            let object_value = eval_string_expr(object, state, cond, ctx)?;
            let (value, ty) = eval_string_method_value(
                &object_value,
                "string expression",
                method,
                args,
                state,
                cond,
                ctx,
            )?;
            match (value, ty) {
                (Expr::String(value), Type::String) => Ok(value),
                _ => Err(format!("string method {method} does not return a string")),
            }
        }
    }
}

fn eval_string_array_expr(
    expression: &StringExpr,
    state: &State,
    cond: &mut Vec<Formula>,
    ctx: &mut VcContext<'_>,
) -> Result<Vec<StringExpr>, String> {
    match expression {
        StringExpr::Await(inner) => eval_string_array_expr(inner, state, cond, ctx),
        StringExpr::Method { object, method, args } if method == "split" => {
            let object_value = eval_string_expr(object, state, cond, ctx)?;
            let (value, ty) = eval_string_method_value(
                &object_value,
                "string expression",
                method,
                args,
                state,
                cond,
                ctx,
            )?;
            match (value, ty) {
                (Expr::StringArray(values), Type::StringArray) => Ok(values),
                _ => Err(format!("string method {method} does not return a string array")),
            }
        }
        StringExpr::ArrayIndex { array, index } => {
            let index = &index.value;
            let values = eval_string_array_expr(array, state, cond, ctx)?;
            if *index >= values.len() {
                return Err(format!(
                    "string array index {index} out of bounds (length {})",
                    values.len()
                ));
            }
            let value = eval_string_expr(&values[*index], state, cond, ctx)?;
            Ok(vec![StringExpr::Const(value)])
        }
        _ => Err("string expression is not a string array".to_owned()),
    }
}

fn eval_string_method(
    object: &str,
    method: &str,
    args: &[Expr],
    state: &State,
    cond: &mut Vec<Formula>,
    ctx: &mut VcContext<'_>,
) -> Result<(Expr, Type), String> {
    let Some(string) = state.string_of(object).cloned() else {
        return Err(format!("unbound string variable {object}"));
    };
    eval_string_method_value(&string, object, method, args, state, cond, ctx)
}

fn eval_string_method_value(
    string: &str,
    object_label: &str,
    method: &str,
    args: &[Expr],
    state: &State,
    cond: &mut Vec<Formula>,
    ctx: &mut VcContext<'_>,
) -> Result<(Expr, Type), String> {
    if !string.is_ascii() {
        return Err(format!(
            "string method {method} is only supported for ASCII strings ({object_label})"
        ));
    }
    let length = i128::try_from(string.len()).map_err(|_| "string length overflow".to_owned())?;
    match method {
        "charAt" => {
            check_arity(args, 1, 1, method)?;
            let index = number_arg(args, 0, state, cond, ctx, method)?;
            let result = if index < 0 || index >= length {
                String::new()
            } else {
                (string.as_bytes()[index as usize] as char).to_string()
            };
            Ok((Expr::String(result), Type::String))
        }
        "at" => {
            check_arity(args, 1, 1, method)?;
            let index = number_arg(args, 0, state, cond, ctx, method)?;
            let index = if index < 0 { length.saturating_add(index) } else { index };
            if index < 0 || index >= length {
                return Err("string method at index out of bounds".to_owned());
            }
            let result = (string.as_bytes()[index as usize] as char).to_string();
            Ok((Expr::String(result), Type::String))
        }
        "startsWith" => {
            check_arity(args, 1, 2, method)?;
            let prefix = string_arg(args, 0, state, cond, ctx, method)?;
            let position =
                if args.len() == 2 { number_arg(args, 1, state, cond, ctx, method)? } else { 0 };
            let position = position.clamp(0, length) as usize;
            let result = string[position..].starts_with(&prefix);
            let result = if result { BoolExpr::True } else { BoolExpr::False };
            Ok((Expr::Bool(result), Type::Boolean))
        }
        "endsWith" => {
            check_arity(args, 1, 2, method)?;
            let suffix = string_arg(args, 0, state, cond, ctx, method)?;
            let end = if args.len() == 2 {
                number_arg(args, 1, state, cond, ctx, method)?
            } else {
                length
            };
            let end = end.clamp(0, length) as usize;
            let result = string[..end].ends_with(&suffix);
            let result = if result { BoolExpr::True } else { BoolExpr::False };
            Ok((Expr::Bool(result), Type::Boolean))
        }
        "includes" => {
            check_arity(args, 1, 2, method)?;
            let search = string_arg(args, 0, state, cond, ctx, method)?;
            let position =
                if args.len() == 2 { number_arg(args, 1, state, cond, ctx, method)? } else { 0 };
            let position = position.clamp(0, length) as usize;
            let result = string[position..].contains(&search);
            let result = if result { BoolExpr::True } else { BoolExpr::False };
            Ok((Expr::Bool(result), Type::Boolean))
        }
        "indexOf" => {
            check_arity(args, 1, 2, method)?;
            let search = string_arg(args, 0, state, cond, ctx, method)?;
            let position =
                if args.len() == 2 { number_arg(args, 1, state, cond, ctx, method)? } else { 0 };
            let position = position.clamp(0, length);
            let value = if search.is_empty() {
                position
            } else {
                string[position as usize..]
                    .find(&search)
                    .map_or(-1, |index| position + index as i128)
            };
            Ok((Expr::Num(NumExpr::Const(value)), Type::Number))
        }
        "lastIndexOf" => {
            check_arity(args, 1, 2, method)?;
            let search = string_arg(args, 0, state, cond, ctx, method)?;
            let position = if args.len() == 2 {
                number_arg(args, 1, state, cond, ctx, method)?
            } else {
                length
            };
            let position = position.clamp(0, length);
            let value = if search.is_empty() {
                position
            } else {
                let search_length = i128::try_from(search.len())
                    .map_err(|_| "string length overflow".to_owned())?;
                let end = position.saturating_add(search_length).min(length);
                string[..end as usize].rfind(&search).map_or(-1, |index| index as i128)
            };
            Ok((Expr::Num(NumExpr::Const(value)), Type::Number))
        }
        "toUpperCase" => {
            check_arity(args, 0, 0, method)?;
            Ok((Expr::String(string.to_ascii_uppercase()), Type::String))
        }
        "toLowerCase" => {
            check_arity(args, 0, 0, method)?;
            Ok((Expr::String(string.to_ascii_lowercase()), Type::String))
        }
        "trim" => {
            check_arity(args, 0, 0, method)?;
            Ok((Expr::String(string.trim().to_owned()), Type::String))
        }
        "trimStart" | "trimLeft" => {
            check_arity(args, 0, 0, method)?;
            Ok((Expr::String(string.trim_start().to_owned()), Type::String))
        }
        "trimEnd" | "trimRight" => {
            check_arity(args, 0, 0, method)?;
            Ok((Expr::String(string.trim_end().to_owned()), Type::String))
        }
        "substring" => {
            check_arity(args, 1, 2, method)?;
            let start = number_arg(args, 0, state, cond, ctx, method)?;
            let end = if args.len() == 2 {
                number_arg(args, 1, state, cond, ctx, method)?
            } else {
                length
            };
            let start = start.clamp(0, length) as usize;
            let end = end.clamp(0, length) as usize;
            let (start, end) = if start > end { (end, start) } else { (start, end) };
            Ok((Expr::String(string[start..end].to_owned()), Type::String))
        }
        "slice" => {
            check_arity(args, 1, 2, method)?;
            let start = number_arg(args, 0, state, cond, ctx, method)?;
            let end = if args.len() == 2 {
                number_arg(args, 1, state, cond, ctx, method)?
            } else {
                length
            };
            let normalize = |index: i128| -> usize {
                if index < 0 {
                    (length + index).max(0) as usize
                } else {
                    index.min(length) as usize
                }
            };
            let start = normalize(start);
            let end = normalize(end);
            let result = if start < end { string[start..end].to_owned() } else { String::new() };
            Ok((Expr::String(result), Type::String))
        }
        "substr" => {
            check_arity(args, 1, 2, method)?;
            let start = number_arg(args, 0, state, cond, ctx, method)?;
            let start = if start < 0 { (length + start).max(0) } else { start.min(length) };
            let count = if args.len() == 2 {
                number_arg(args, 1, state, cond, ctx, method)?
            } else {
                length - start
            };
            let result = if count <= 0 {
                String::new()
            } else {
                let end = start.saturating_add(count).min(length);
                string[start as usize..end as usize].to_owned()
            };
            Ok((Expr::String(result), Type::String))
        }
        "repeat" => {
            check_arity(args, 1, 1, method)?;
            let count = number_arg(args, 0, state, cond, ctx, method)?;
            if count < 0 {
                return Err("string method repeat expects a non-negative count".to_owned());
            }
            if count > 1000 {
                return Err("string method repeat count is too large".to_owned());
            }
            Ok((Expr::String(string.repeat(count as usize)), Type::String))
        }
        "concat" => {
            let mut result = string.to_owned();
            for index in 0..args.len() {
                let other = string_arg(args, index, state, cond, ctx, method)?;
                result.push_str(&other);
            }
            Ok((Expr::String(result), Type::String))
        }
        "replace" => {
            check_arity(args, 2, 2, method)?;
            let search = string_arg(args, 0, state, cond, ctx, method)?;
            let replacement = string_arg(args, 1, state, cond, ctx, method)?;
            let result = if let Some(index) = string.find(&search) {
                let prefix = &string[..index];
                let suffix = &string[index + search.len()..];
                let expanded = expand_replacement(&replacement, &search, prefix, suffix);
                format!("{prefix}{expanded}{suffix}")
            } else {
                string.to_owned()
            };
            Ok((Expr::String(result), Type::String))
        }
        "replaceAll" => {
            check_arity(args, 2, 2, method)?;
            let search = string_arg(args, 0, state, cond, ctx, method)?;
            let replacement = string_arg(args, 1, state, cond, ctx, method)?;
            let mut result = String::new();
            if search.is_empty() {
                for position in 0..=string.len() {
                    let prefix = &string[..position];
                    let suffix = &string[position..];
                    result.push_str(&expand_replacement(&replacement, "", prefix, suffix));
                    if position < string.len() {
                        result.push_str(&string[position..=position]);
                    }
                }
            } else {
                let mut cursor = 0;
                while let Some(relative) = string[cursor..].find(&search) {
                    let index = cursor + relative;
                    let prefix = &string[..index];
                    let suffix = &string[index + search.len()..];
                    result.push_str(&string[cursor..index]);
                    result.push_str(&expand_replacement(&replacement, &search, prefix, suffix));
                    cursor = index + search.len();
                }
                result.push_str(&string[cursor..]);
            }
            Ok((Expr::String(result), Type::String))
        }
        "split" => {
            check_arity(args, 0, 2, method)?;
            let separator = if args.is_empty() {
                None
            } else {
                Some(string_arg(args, 0, state, cond, ctx, method)?)
            };
            let limit = if args.len() == 2 {
                let limit = number_arg(args, 1, state, cond, ctx, method)?;
                if limit < 0 {
                    return Err("string method split limit must be non-negative".to_owned());
                }
                if limit > 1000 {
                    return Err("string method split limit is too large".to_owned());
                }
                Some(limit as usize)
            } else {
                None
            };
            let mut parts: Vec<String> = match separator {
                None => vec![string.to_owned()],
                Some(separator) if separator.is_empty() => {
                    string.chars().map(|character| character.to_string()).collect()
                }
                Some(separator) => string.split(&separator).map(str::to_owned).collect(),
            };
            if let Some(limit) = limit {
                parts.truncate(limit);
            }
            let values = parts.into_iter().map(StringExpr::Const).collect();
            Ok((Expr::StringArray(values), Type::StringArray))
        }
        "padStart" => {
            check_arity(args, 1, 2, method)?;
            let target = number_arg(args, 0, state, cond, ctx, method)?;
            if target < 0 {
                return Err("string method padStart target length must be non-negative".to_owned());
            }
            if target > 10000 {
                return Err("string method padStart target length is too large".to_owned());
            }
            let pad = if args.len() == 2 {
                string_arg(args, 1, state, cond, ctx, method)?
            } else {
                " ".to_owned()
            };
            let target = target as usize;
            if string.len() >= target || pad.is_empty() {
                return Ok((Expr::String(string.to_owned()), Type::String));
            }
            let mut prefix = String::new();
            while prefix.len() + string.len() < target {
                prefix.push_str(&pad);
            }
            prefix.truncate(target - string.len());
            prefix.push_str(string);
            Ok((Expr::String(prefix), Type::String))
        }
        "padEnd" => {
            check_arity(args, 1, 2, method)?;
            let target = number_arg(args, 0, state, cond, ctx, method)?;
            if target < 0 {
                return Err("string method padEnd target length must be non-negative".to_owned());
            }
            if target > 10000 {
                return Err("string method padEnd target length is too large".to_owned());
            }
            let pad = if args.len() == 2 {
                string_arg(args, 1, state, cond, ctx, method)?
            } else {
                " ".to_owned()
            };
            let target = target as usize;
            if string.len() >= target || pad.is_empty() {
                return Ok((Expr::String(string.to_owned()), Type::String));
            }
            let mut result = string.to_owned();
            while result.len() < target {
                result.push_str(&pad);
            }
            result.truncate(target);
            Ok((Expr::String(result), Type::String))
        }
        "charCodeAt" => {
            check_arity(args, 1, 1, method)?;
            let index = number_arg(args, 0, state, cond, ctx, method)?;
            if index < 0 || index >= length {
                return Err("string method charCodeAt index out of bounds".to_owned());
            }
            let value = string.as_bytes()[index as usize] as i128;
            Ok((Expr::Num(NumExpr::Const(value)), Type::Number))
        }
        "codePointAt" => {
            check_arity(args, 1, 1, method)?;
            let index = number_arg(args, 0, state, cond, ctx, method)?;
            if index < 0 || index >= length {
                return Err("string method codePointAt index out of bounds".to_owned());
            }
            let value = string.as_bytes()[index as usize] as i128;
            Ok((Expr::Num(NumExpr::Const(value)), Type::Number))
        }
        "localeCompare" => {
            check_arity(args, 1, 1, method)?;
            let other = string_arg(args, 0, state, cond, ctx, method)?;
            let value = match string.cmp(&other) {
                Ordering::Less => -1,
                Ordering::Equal => 0,
                Ordering::Greater => 1,
            };
            Ok((Expr::Num(NumExpr::Const(value)), Type::Number))
        }
        "normalize" => {
            check_arity(args, 0, 1, method)?;
            if args.len() == 1 {
                let form = string_arg(args, 0, state, cond, ctx, method)?;
                if !matches!(form.as_str(), "NFC" | "NFD" | "NFKC" | "NFKD") {
                    return Err(
                        "string method normalize expects a valid normalization form".to_owned()
                    );
                }
            }
            Ok((Expr::String(string.to_owned()), Type::String))
        }
        "toString" | "valueOf" => {
            check_arity(args, 0, 0, method)?;
            Ok((Expr::String(string.to_owned()), Type::String))
        }
        _ => Err(format!("unsupported string method {method}")),
    }
}

fn check_arity(args: &[Expr], min: usize, max: usize, method: &str) -> Result<(), String> {
    if args.len() < min || args.len() > max {
        if min == max {
            return Err(format!("string method {method} expects {min} argument(s)"));
        }
        return Err(format!("string method {method} expects {min} to {max} arguments"));
    }
    Ok(())
}

fn expand_replacement(replacement: &str, matched: &str, prefix: &str, suffix: &str) -> String {
    let mut result = String::new();
    let mut chars = replacement.chars().peekable();
    while let Some(ch) = chars.next() {
        if ch == '$' {
            match chars.peek() {
                Some('$') => {
                    chars.next();
                    result.push('$');
                }
                Some('&') => {
                    chars.next();
                    result.push_str(matched);
                }
                Some('`') => {
                    chars.next();
                    result.push_str(prefix);
                }
                Some('\'') => {
                    chars.next();
                    result.push_str(suffix);
                }
                _ => result.push('$'),
            }
        } else {
            result.push(ch);
        }
    }
    result
}

fn string_arg(
    args: &[Expr],
    index: usize,
    state: &State,
    cond: &mut Vec<Formula>,
    ctx: &mut VcContext<'_>,
    method: &str,
) -> Result<String, String> {
    let Some(arg) = args.get(index) else {
        return Err(format!("string method {method} is missing argument {}", index + 1));
    };
    let (value, ty) = eval_expr(arg, state, cond, ctx)?;
    if ty != Type::String {
        return Err(format!("string method {method} expects a string argument"));
    }
    let Expr::String(value) = value else {
        return Err(format!("string method {method} expects a string argument"));
    };
    Ok(value)
}

fn number_arg(
    args: &[Expr],
    index: usize,
    state: &State,
    cond: &mut Vec<Formula>,
    ctx: &mut VcContext<'_>,
    method: &str,
) -> Result<i128, String> {
    let Some(arg) = args.get(index) else {
        return Err(format!("string method {method} is missing argument {}", index + 1));
    };
    let (value, ty) = eval_expr(arg, state, cond, ctx)?;
    if ty != Type::Number {
        return Err(format!("string method {method} expects a numeric argument"));
    }
    let Expr::Num(number) = value else {
        return Err(format!("string method {method} expects a numeric argument"));
    };
    let NumExpr::Const(value) = number else {
        return Err(format!("string method {method} expects a constant numeric argument"));
    };
    Ok(value)
}

fn eval_call(
    name: &str,
    args: &[Expr],
    awaited: bool,
    state: &State,
    cond: &mut Vec<Formula>,
    ctx: &mut VcContext<'_>,
) -> Result<(Expr, Type), String> {
    match name {
        "Math.abs" => {
            if args.len() != 1 {
                return Err("Math.abs expects 1 argument".to_owned());
            }
            let (value, ty) = eval_expr(&args[0], state, cond, ctx)?;
            if ty != Type::Number {
                return Err("Math.abs expects a number".to_owned());
            }
            let Expr::Num(number) = value else {
                return Err("Math.abs expects a numeric argument".to_owned());
            };
            let fresh = ctx.fresh("abs");
            let result = NumExpr::Var(fresh);
            let result_lin = result.to_lin()?;
            let arg_lin = number.to_lin()?;
            let neg_arg_lin =
                arg_lin.neg().ok_or_else(|| "cannot negate Math.abs argument".to_owned())?;
            cond.push(Formula::le(Lin::zero(), result_lin.clone()));
            cond.push(Formula::or(
                Formula::eq(result_lin.clone(), arg_lin),
                Formula::eq(result_lin, neg_arg_lin),
            ));
            return Ok((Expr::Num(result), Type::Number));
        }
        "Math.min" | "Math.max" => {
            if args.len() != 2 {
                return Err(format!("{name} expects 2 arguments"));
            }
            let mut values = Vec::with_capacity(2);
            for argument in args {
                let (value, ty) = eval_expr(argument, state, cond, ctx)?;
                if ty != Type::Number {
                    return Err(format!("{name} expects numbers"));
                }
                let Expr::Num(number) = value else {
                    return Err(format!("{name} expects numeric arguments"));
                };
                values.push(number);
            }
            let fresh = ctx.fresh(if name == "Math.min" { "min" } else { "max" });
            let result = NumExpr::Var(fresh);
            let result_lin = result.to_lin()?;
            let left_lin = values[0].to_lin()?;
            let right_lin = values[1].to_lin()?;
            if name == "Math.min" {
                cond.push(Formula::le(result_lin.clone(), left_lin.clone()));
                cond.push(Formula::le(result_lin.clone(), right_lin.clone()));
            } else {
                cond.push(Formula::le(left_lin.clone(), result_lin.clone()));
                cond.push(Formula::le(right_lin.clone(), result_lin.clone()));
            }
            cond.push(Formula::or(
                Formula::eq(result_lin.clone(), left_lin),
                Formula::eq(result_lin, right_lin),
            ));
            return Ok((Expr::Num(result), Type::Number));
        }
        "Math.floor" | "Math.ceil" | "Math.round" | "Math.sign" | "Math.trunc" | "Math.sqrt"
        | "Math.cbrt" | "Math.exp" | "Math.sin" | "Math.cos" | "Math.log" | "Math.log2"
        | "Math.log10" | "Math.log1p" | "Math.atan" | "Math.asin" | "Math.acos" => {
            return eval_unary_number_call(name, args, state, cond, ctx);
        }
        "Math.atan2" | "Math.hypot" => {
            return eval_binary_number_call(name, args, state, cond, ctx);
        }
        _ => {}
    }
    if let Some((object, method)) = name.rsplit_once('.')
        && state.type_of(object) == Some(Type::String)
    {
        return eval_string_method(object, method, args, state, cond, ctx);
    }
    let callee = ctx
        .program
        .functions
        .iter()
        .find(|function| function.name == name)
        .cloned()
        .ok_or_else(|| format!("call to unknown function {name}"))?;
    if callee.is_async && !awaited {
        return Err(format!("call to async function {name} must be awaited"));
    }
    if args.len() != callee.params.len() {
        return Err(format!(
            "call to {name} has {} arguments, expected {}",
            args.len(),
            callee.params.len()
        ));
    }
    let mut values = Vec::with_capacity(args.len());
    for argument in args {
        values.push(eval_expr(argument, state, cond, ctx)?);
    }
    let mut nums = BTreeMap::new();
    let mut bools = BTreeMap::new();
    for (param, (value, ty)) in callee.params.iter().zip(values.iter()) {
        if *ty != param.ty {
            return Err(format!(
                "argument type mismatch for {name}: expected {:?}, got {:?}",
                param.ty, ty
            ));
        }
        match param.ty {
            Type::Number => {
                let Expr::Num(number) = value else {
                    return Err(format!("expected a numeric argument for {name}"));
                };
                nums.insert(param.name.clone(), number.clone());
                nums.insert(format!("old({})", param.name), number.clone());
            }
            Type::Boolean => {
                let Expr::Bool(boolean) = value else {
                    return Err(format!("expected a boolean argument for {name}"));
                };
                bools.insert(param.name.clone(), boolean.clone());
                bools.insert(format!("old({})", param.name), boolean.clone());
            }
            Type::Void => return Err(format!("void parameter in {name}")),
            Type::NumberArray => {
                return Err(format!("array parameter in {name} is not supported"));
            }
            Type::StringArray => {
                return Err(format!("string array parameter in {name} is not supported"));
            }
            Type::String => {
                return Err(format!("string parameter in {name} is not supported"));
            }
        }
    }
    let callee_trusted = callee.trusted;
    let callee_declared =
        callee.verified || !callee.requires.is_empty() || !callee.ensures.is_empty();
    let callee_unverified = !callee_trusted && !callee_declared;
    if ctx.total {
        if callee.name == ctx.function.name {
            return Err("recursive total functions are not yet supported".to_owned());
        }
        if callee_unverified {
            return Err(format!("total function calls unverified function {name}"));
        }
        if !callee.total && !callee_trusted {
            return Err(format!("total function calls non-total function {name}"));
        }
    }
    if ctx.never_panics {
        if callee_unverified {
            return Err(format!("never_panics function calls unverified function {name}"));
        }
        if !callee.never_panics && !callee.total && !callee_trusted {
            return Err(format!("never_panics function calls function {name} that may panic"));
        }
    }
    if callee_trusted {
        ctx.add_axiom(format!("trusted function {name}: requires/ensures"));
    }
    if callee_unverified {
        if ctx.mode == Mode::Strict {
            return Err(format!("call to unverified function {name} in strict mode"));
        }
        ctx.add_warning(format!("call to unverified function {name}; no contract is assumed"));
    }
    for requires in &callee.requires {
        let formula = requires.subst(&nums, &bools).to_formula()?;
        ctx.add_obligation("call-requires", cond.as_slice(), formula, ctx.function.line);
    }
    if callee.return_type == Type::Void {
        if !callee.ensures.is_empty() {
            return Err(format!("ensures on void function {name} is not supported"));
        }
        return Ok((Expr::Bool(BoolExpr::True), Type::Void));
    }
    let fresh = ctx.fresh("call");
    let mut ens_nums = nums;
    let mut ens_bools = bools;
    match callee.return_type {
        Type::Number => {
            ens_nums.insert("result".to_owned(), NumExpr::Var(fresh.clone()));
        }
        Type::Boolean => {
            ens_bools.insert("result".to_owned(), BoolExpr::Var(fresh.clone()));
        }
        Type::Void => {}
        Type::NumberArray => {
            return Err(format!("array return type in {name} is not supported"));
        }
        Type::StringArray => {
            return Err(format!("string array return type in {name} is not supported"));
        }
        Type::String => {
            return Err(format!("string return type in {name} is not supported"));
        }
    }
    for ensures in &callee.ensures {
        let formula = ensures.subst(&ens_nums, &ens_bools).to_formula()?;
        cond.push(formula);
    }
    match callee.return_type {
        Type::Number => Ok((Expr::Num(NumExpr::Var(fresh)), Type::Number)),
        Type::Boolean => Ok((Expr::Bool(BoolExpr::Var(fresh)), Type::Boolean)),
        Type::Void => Ok((Expr::Bool(BoolExpr::True), Type::Void)),
        Type::NumberArray => Err(format!("array return type in {name} is not supported")),
        Type::StringArray => Err(format!("string array return type in {name} is not supported")),
        Type::String => Err(format!("string return type in {name} is not supported")),
    }
}

fn eval_unary_number_call(
    name: &str,
    args: &[Expr],
    state: &State,
    cond: &mut Vec<Formula>,
    ctx: &mut VcContext<'_>,
) -> Result<(Expr, Type), String> {
    if args.len() != 1 {
        return Err(format!("{name} expects 1 argument"));
    }
    let (value, ty) = eval_expr(&args[0], state, cond, ctx)?;
    if ty != Type::Number {
        return Err(format!("{name} expects a number"));
    }
    let Expr::Num(number) = value else {
        return Err(format!("{name} expects a numeric argument"));
    };
    let prefix = match name {
        "Math.floor" => "floor",
        "Math.ceil" => "ceil",
        "Math.round" => "round",
        "Math.sign" => "sign",
        "Math.trunc" => "trunc",
        "Math.sqrt" => "sqrt",
        "Math.cbrt" => "cbrt",
        "Math.exp" => "exp",
        "Math.sin" => "sin",
        "Math.cos" => "cos",
        "Math.log" => "log",
        "Math.log2" => "log2",
        "Math.log10" => "log10",
        "Math.log1p" => "log1p",
        "Math.atan" => "atan",
        "Math.asin" => "asin",
        "Math.acos" => "acos",
        _ => "math",
    };
    let fresh = ctx.fresh(prefix);
    let result = NumExpr::Var(fresh);
    let result_lin = result.to_lin()?;
    let arg_lin = number.to_lin()?;
    let zero = Lin::zero();
    let one = Lin::constant(Rat::from_i128(1));
    let minus_one = Lin::constant(Rat::from_i128(-1));
    let two_lin = Lin::constant(Rat::from_i128(2));
    let minus_two = Lin::constant(Rat::from_i128(-2));
    let four = Lin::constant(Rat::from_i128(4));
    match name {
        "Math.floor" => {
            cond.push(Formula::le(result_lin.clone(), arg_lin.clone()));
            let result_plus_one =
                result_lin.add(&one).ok_or_else(|| "cannot add to Math.floor result".to_owned())?;
            cond.push(Formula::lt(arg_lin, result_plus_one));
        }
        "Math.ceil" => {
            cond.push(Formula::le(arg_lin.clone(), result_lin.clone()));
            let arg_plus_one =
                arg_lin.add(&one).ok_or_else(|| "cannot add to Math.ceil argument".to_owned())?;
            cond.push(Formula::lt(result_lin, arg_plus_one));
        }
        "Math.round" => {
            let two = Rat::from_i128(2);
            let two_result =
                result_lin.scale(two).ok_or_else(|| "cannot scale Math.round result".to_owned())?;
            let two_arg =
                arg_lin.scale(two).ok_or_else(|| "cannot scale Math.round argument".to_owned())?;
            let two_arg_minus_one = two_arg
                .sub(&one)
                .ok_or_else(|| "cannot subtract from Math.round argument".to_owned())?;
            let two_arg_plus_one =
                two_arg.add(&one).ok_or_else(|| "cannot add to Math.round argument".to_owned())?;
            cond.push(Formula::le(two_arg_minus_one, two_result.clone()));
            cond.push(Formula::le(two_result, two_arg_plus_one));
        }
        "Math.sign" => {
            cond.push(Formula::or(
                Formula::or(
                    Formula::eq(result_lin.clone(), minus_one.clone()),
                    Formula::eq(result_lin.clone(), zero.clone()),
                ),
                Formula::eq(result_lin.clone(), one.clone()),
            ));
            cond.push(Formula::implies(
                Formula::lt(zero.clone(), arg_lin.clone()),
                Formula::eq(result_lin.clone(), one),
            ));
            cond.push(Formula::implies(
                Formula::lt(arg_lin.clone(), zero.clone()),
                Formula::eq(result_lin.clone(), minus_one),
            ));
            cond.push(Formula::implies(
                Formula::eq(arg_lin, zero.clone()),
                Formula::eq(result_lin, zero),
            ));
        }
        "Math.trunc" => {
            let result_plus_one =
                result_lin.add(&one).ok_or_else(|| "cannot add to Math.trunc result".to_owned())?;
            let arg_plus_one =
                arg_lin.add(&one).ok_or_else(|| "cannot add to Math.trunc argument".to_owned())?;
            cond.push(Formula::implies(
                Formula::le(zero.clone(), arg_lin.clone()),
                Formula::and(
                    Formula::le(result_lin.clone(), arg_lin.clone()),
                    Formula::lt(arg_lin.clone(), result_plus_one),
                ),
            ));
            cond.push(Formula::implies(
                Formula::lt(arg_lin.clone(), zero),
                Formula::and(
                    Formula::le(arg_lin, result_lin.clone()),
                    Formula::lt(result_lin, arg_plus_one),
                ),
            ));
        }
        "Math.sqrt" => {
            cond.push(Formula::implies(
                Formula::le(zero.clone(), arg_lin),
                Formula::le(zero, result_lin),
            ));
        }
        "Math.cbrt" => {
            cond.push(Formula::implies(
                Formula::le(zero.clone(), arg_lin.clone()),
                Formula::le(zero.clone(), result_lin.clone()),
            ));
            cond.push(Formula::implies(
                Formula::le(arg_lin, zero.clone()),
                Formula::le(result_lin, zero),
            ));
        }
        "Math.exp" => {
            cond.push(Formula::lt(zero, result_lin));
        }
        "Math.sin" | "Math.cos" => {
            cond.push(Formula::le(minus_one, result_lin.clone()));
            cond.push(Formula::le(result_lin, one));
        }
        "Math.log" | "Math.log2" | "Math.log10" => {
            cond.push(Formula::implies(
                Formula::le(one.clone(), arg_lin.clone()),
                Formula::le(zero.clone(), result_lin.clone()),
            ));
            cond.push(Formula::implies(
                Formula::and(Formula::lt(zero.clone(), arg_lin.clone()), Formula::le(arg_lin, one)),
                Formula::le(result_lin, zero),
            ));
        }
        "Math.log1p" => {
            cond.push(Formula::implies(
                Formula::le(zero.clone(), arg_lin.clone()),
                Formula::le(zero.clone(), result_lin.clone()),
            ));
            cond.push(Formula::implies(
                Formula::and(
                    Formula::lt(minus_one, arg_lin.clone()),
                    Formula::le(arg_lin, zero.clone()),
                ),
                Formula::le(result_lin, zero),
            ));
        }
        "Math.atan" => {
            cond.push(Formula::lt(minus_two, result_lin.clone()));
            cond.push(Formula::lt(result_lin, two_lin));
        }
        "Math.asin" => {
            cond.push(Formula::le(minus_two, result_lin.clone()));
            cond.push(Formula::le(result_lin, two_lin));
        }
        "Math.acos" => {
            cond.push(Formula::le(zero, result_lin.clone()));
            cond.push(Formula::le(result_lin, four));
        }
        _ => return Err(format!("unsupported unary Math built-in {name}")),
    }
    Ok((Expr::Num(result), Type::Number))
}

fn eval_binary_number_call(
    name: &str,
    args: &[Expr],
    state: &State,
    cond: &mut Vec<Formula>,
    ctx: &mut VcContext<'_>,
) -> Result<(Expr, Type), String> {
    if args.len() != 2 {
        return Err(format!("{name} expects 2 arguments"));
    }
    let mut values = Vec::with_capacity(2);
    for argument in args {
        let (value, ty) = eval_expr(argument, state, cond, ctx)?;
        if ty != Type::Number {
            return Err(format!("{name} expects numbers"));
        }
        let Expr::Num(number) = value else {
            return Err(format!("{name} expects numeric arguments"));
        };
        values.push(number);
    }
    let prefix = match name {
        "Math.atan2" => "atan2",
        "Math.hypot" => "hypot",
        _ => "math",
    };
    let fresh = ctx.fresh(prefix);
    let result = NumExpr::Var(fresh);
    let result_lin = result.to_lin()?;
    let first_lin = values[0].to_lin()?;
    let second_lin = values[1].to_lin()?;
    let zero = Lin::zero();
    let four = Lin::constant(Rat::from_i128(4));
    let minus_four = Lin::constant(Rat::from_i128(-4));
    match name {
        "Math.atan2" => {
            cond.push(Formula::le(minus_four, result_lin.clone()));
            cond.push(Formula::le(result_lin, four));
        }
        "Math.hypot" => {
            let neg_first =
                first_lin.neg().ok_or_else(|| "cannot negate Math.hypot argument".to_owned())?;
            let neg_second =
                second_lin.neg().ok_or_else(|| "cannot negate Math.hypot argument".to_owned())?;
            cond.push(Formula::le(zero, result_lin.clone()));
            cond.push(Formula::le(first_lin, result_lin.clone()));
            cond.push(Formula::le(neg_first, result_lin.clone()));
            cond.push(Formula::le(second_lin, result_lin.clone()));
            cond.push(Formula::le(neg_second, result_lin));
        }
        _ => return Err(format!("unsupported binary Math built-in {name}")),
    }
    Ok((Expr::Num(result), Type::Number))
}

fn assigned_vars(stmts: &[Stmt]) -> BTreeSet<String> {
    let mut names = BTreeSet::new();
    for stmt in stmts {
        match stmt {
            Stmt::Let { name, .. } | Stmt::Assign { name, .. } => {
                names.insert(name.clone());
            }
            Stmt::AssignIndex { name, .. } => {
                names.insert(name.value.clone());
            }
            Stmt::If { then_branch, else_branch, .. } => {
                names.extend(assigned_vars(then_branch));
                names.extend(assigned_vars(else_branch));
            }
            Stmt::While { body, .. } => {
                names.extend(assigned_vars(body));
            }
            Stmt::ForOfVar { name, body, .. } => {
                names.insert(name.clone());
                names.extend(assigned_vars(body));
            }
            Stmt::Try { try_block, catch_block, finally_block, .. } => {
                names.extend(assigned_vars(try_block));
                if let Some(catch_block) = catch_block {
                    names.extend(assigned_vars(catch_block));
                }
                names.extend(assigned_vars(finally_block));
            }
            Stmt::Block(stmts) => {
                names.extend(assigned_vars(stmts));
            }
            Stmt::Return(_)
            | Stmt::Throw(_)
            | Stmt::Assert(_)
            | Stmt::Assume(_)
            | Stmt::Expr(_)
            | Stmt::Break
            | Stmt::Continue => {}
        }
    }
    names
}

pub(crate) fn collect_calls(stmts: &[Stmt]) -> BTreeSet<String> {
    let mut calls = BTreeSet::new();
    for stmt in stmts {
        match stmt {
            Stmt::Let { value, .. }
            | Stmt::Assign { value, .. }
            | Stmt::AssignIndex { value, .. } => {
                collect_calls_expr(value, &mut calls);
            }
            Stmt::If { cond, then_branch, else_branch } => {
                collect_calls_bool(cond, &mut calls);
                calls.extend(collect_calls(then_branch));
                calls.extend(collect_calls(else_branch));
            }
            Stmt::While { cond, invariant, decreases, body } => {
                collect_calls_bool(cond, &mut calls);
                if let Some(invariant) = invariant {
                    collect_calls_bool(invariant, &mut calls);
                }
                if let Some(decreases) = decreases {
                    collect_calls_num(decreases, &mut calls);
                }
                calls.extend(collect_calls(body));
            }
            Stmt::ForOfVar { body, .. } => {
                calls.extend(collect_calls(body));
            }
            Stmt::Try { try_block, catch_block, finally_block, .. } => {
                calls.extend(collect_calls(try_block));
                if let Some(catch_block) = catch_block {
                    calls.extend(collect_calls(catch_block));
                }
                calls.extend(collect_calls(finally_block));
            }
            Stmt::Block(stmts) => {
                calls.extend(collect_calls(stmts));
            }
            Stmt::Return(Some(expression)) | Stmt::Expr(expression) | Stmt::Throw(expression) => {
                collect_calls_expr(expression, &mut calls);
            }
            Stmt::Assert(formula) | Stmt::Assume(formula) => {
                collect_calls_bool(formula, &mut calls);
            }
            Stmt::Break | Stmt::Continue | Stmt::Return(None) => {}
        }
    }
    calls
}

fn collect_calls_expr(expression: &Expr, calls: &mut BTreeSet<String>) {
    match expression {
        Expr::Await(inner) => collect_calls_expr(inner, calls),
        Expr::Call { name, args } => {
            calls.insert(name.clone());
            for argument in args {
                collect_calls_expr(argument, calls);
            }
        }
        Expr::Num(number) => collect_calls_num(number, calls),
        Expr::Bool(boolean) => collect_calls_bool(boolean, calls),
        Expr::Array(elements) => {
            for element in elements {
                collect_calls_expr(element, calls);
            }
        }
        Expr::StringArray(elements) => {
            for element in elements {
                collect_calls_string_expr(element, calls);
            }
        }
        Expr::StringConcat { left, right } => {
            collect_calls_string_expr(left, calls);
            collect_calls_string_expr(right, calls);
        }
        Expr::StringSplit { object, separator, limit } => {
            collect_calls_string_expr(object, calls);
            if let Some(separator) = separator {
                collect_calls_string_expr(separator, calls);
            }
            if let Some(limit) = limit {
                collect_calls_num(limit, calls);
            }
        }
        Expr::StringArrayIndex { array, .. } => collect_calls_expr(array, calls),
        Expr::DynamicError(expression) | Expr::StringValue(expression) => {
            collect_calls_string_expr(expression, calls);
        }
        Expr::Var(_) | Expr::String(_) | Expr::Index { .. } | Expr::Error(_) => {}
    }
}

fn collect_calls_num(expression: &NumExpr, calls: &mut BTreeSet<String>) {
    match expression {
        NumExpr::Const(_) | NumExpr::Var(_) | NumExpr::Index { .. } | NumExpr::Length { .. } => {}
        NumExpr::StringLength(expression) => collect_calls_string_expr(expression, calls),
        NumExpr::StringMethod { object, args, .. } => {
            collect_calls_string_expr(object, calls);
            for argument in args {
                collect_calls_expr(argument, calls);
            }
        }
        NumExpr::Add(left, right)
        | NumExpr::Sub(left, right)
        | NumExpr::Mul(left, right)
        | NumExpr::Div(left, right) => {
            collect_calls_num(left, calls);
            collect_calls_num(right, calls);
        }
        NumExpr::Await(value) | NumExpr::Neg(value) => collect_calls_num(value, calls),
        NumExpr::Call { name, args } => {
            calls.insert(name.clone());
            for argument in args {
                collect_calls_expr(argument, calls);
            }
        }
    }
}

fn collect_calls_bool(expression: &BoolExpr, calls: &mut BTreeSet<String>) {
    match expression {
        BoolExpr::True | BoolExpr::False | BoolExpr::Var(_) => {}
        BoolExpr::StringEq { left, right } => {
            collect_calls_string_expr(left, calls);
            collect_calls_string_expr(right, calls);
        }
        BoolExpr::StringMethod { object, args, .. } => {
            collect_calls_string_expr(object, calls);
            for argument in args {
                collect_calls_expr(argument, calls);
            }
        }
        BoolExpr::Await(value) | BoolExpr::Not(value) => collect_calls_bool(value, calls),
        BoolExpr::And(left, right)
        | BoolExpr::Or(left, right)
        | BoolExpr::Implies(left, right)
        | BoolExpr::Iff(left, right) => {
            collect_calls_bool(left, calls);
            collect_calls_bool(right, calls);
        }
        BoolExpr::Compare(_, left, right) => {
            collect_calls_num(left, calls);
            collect_calls_num(right, calls);
        }
        BoolExpr::Call { name, args } => {
            calls.insert(name.clone());
            for argument in args {
                collect_calls_expr(argument, calls);
            }
        }
    }
}

fn collect_calls_string_expr(expression: &StringExpr, calls: &mut BTreeSet<String>) {
    match expression {
        StringExpr::Const(_) | StringExpr::Var(_) | StringExpr::Index { .. } => {}
        StringExpr::Await(inner) => collect_calls_string_expr(inner, calls),
        StringExpr::ArrayIndex { array, .. } => collect_calls_string_expr(array, calls),
        StringExpr::Concat(left, right) => {
            collect_calls_string_expr(left, calls);
            collect_calls_string_expr(right, calls);
        }
        StringExpr::Method { object, args, .. } => {
            collect_calls_string_expr(object, calls);
            for argument in args {
                collect_calls_expr(argument, calls);
            }
        }
    }
}
