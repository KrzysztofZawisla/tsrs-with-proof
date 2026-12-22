//! Optional external decision procedure for functions with inductive loop invariants.
//! Only generated identifiers reach SMT-LIB. Rechecking always invokes Z3.
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::io::Write as _;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

use crate::ir::{Arithmetic, BoolExpr, CmpOp, Expr, Function, NumExpr, Stmt, Type};
use crate::vc::{FunctionReport, FunctionStatus, ObligationReport};

type Env = BTreeMap<String, (Type, String)>;
type Result<T> = std::result::Result<T, String>;

fn solve(query: &str) -> Result<()> {
    let path = std::env::var_os("TSRS_PROOF_Z3")
        .map(std::path::PathBuf::from)
        .filter(|path| path.is_absolute())
        .ok_or("set TSRS_PROOF_Z3 to an absolute Z3 executable or z3-solver module directory")?;
    let mut command = if path.is_dir() {
        let mut node = Command::new("node");
        node.args(["-e", include_str!("z3.cjs")]).arg(path);
        node
    } else {
        let mut native = Command::new(path);
        native.args(["-in", "-smt2"]);
        native
    };
    let mut child = command
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .map_err(|e| format!("cannot start Z3: {e}"))?;
    let start = Instant::now();
    let mut input = child.stdin.take().ok_or("missing Z3 input")?;
    let bytes = query.as_bytes().to_vec();
    let writer = std::thread::spawn(move || input.write_all(&bytes));
    loop {
        match child.try_wait() {
            Ok(Some(_)) => break,
            Ok(None) if start.elapsed() < Duration::from_secs(12) => {
                std::thread::sleep(Duration::from_millis(10));
            }
            _ => {
                let _ = child.kill();
                let _ = child.wait();
                return Err("Z3 timed out or stopped responding".to_owned());
            }
        }
    }
    let output = child.wait_with_output().map_err(|e| e.to_string())?;
    if !output.status.success() || !matches!(writer.join(), Ok(Ok(()))) {
        return Err("Z3 failed to process the verification condition".to_owned());
    }
    match String::from_utf8_lossy(&output.stdout).trim() {
        "unsat" => Ok(()),
        "sat" => Err("Z3 found a counterexample".to_owned()),
        "unknown" => Err("Z3 returned unknown".to_owned()),
        _ => Err("invalid Z3 response".to_owned()),
    }
}

type Path = (Env, String);

#[derive(Default)]
struct Transfers {
    exits: Vec<Path>,
    back_edges: Vec<Path>,
}

struct Query<'a> {
    function: &'a Function,
    fp: bool,
    script: String,
    failures: Vec<String>,
    symbols: usize,
    loops: Vec<Transfers>,
    guard: String,
}

impl Query<'_> {
    fn define(&mut self, ty: Type, value: Option<&str>) -> Result<String> {
        let sort = match ty {
            Type::Boolean => "Bool",
            Type::Number if self.fp => "(_ FloatingPoint 11 53)",
            Type::Number => "Real",
            Type::NumberArray if self.function.heap && !self.fp => "(Array Real Real)",
            Type::BooleanArray if self.function.heap && !self.fp => "(Array Real Bool)",
            _ => return Err("SMT requires number or boolean values".to_owned()),
        };
        self.symbols += 1;
        if self.symbols > 8192 || self.script.len() > 1_000_000 {
            return Err("SMT expression budget exceeded".to_owned());
        }
        let name = format!("v{}", self.symbols);
        let _ = writeln!(self.script, "(declare-const {name} {sort})");
        if let Some(value) = value {
            let _ = writeln!(self.script, "(assert (= {name} {value}))");
        }
        Ok(name)
    }

    fn checked_index(&mut self, name: &str, index: &NumExpr, env: &Env) -> Result<String> {
        let index = self.number(index, env)?;
        let size = lookup(env, &format!("#length:{name}"), Type::Number)?;
        self.failures
            .push(format!("(and {} (not (and (>= {index} 0) (< {index} {size}))))", self.guard));
        Ok(index)
    }

    fn number(&mut self, expr: &NumExpr, env: &Env) -> Result<String> {
        let term = match expr {
            NumExpr::Length { name } if name.awaits == 0 => {
                return lookup(env, &format!("#length:{}", name.value), Type::Number);
            }
            NumExpr::DynamicIndex { name, index, .. } if name.awaits == 0 => {
                let array = lookup(env, &name.value, Type::NumberArray)?;
                let slot = self.checked_index(&name.value, index, env)?;
                format!("(select {array} {slot})")
            }
            NumExpr::Decimal(text) if self.fp => {
                let bits = text.parse::<f64>().map_err(|e| e.to_string())?.to_bits();
                format!("((_ to_fp 11 53) #x{bits:016x})")
            }
            NumExpr::Decimal(text) => {
                let (whole, frac) = text.split_once('.').ok_or("expected decimal real")?;
                if whole.is_empty()
                    || frac.is_empty()
                    || !whole.bytes().chain(frac.bytes()).all(|b| b.is_ascii_digit())
                {
                    return Err("unsupported real literal".to_owned());
                }
                text.clone()
            }
            NumExpr::Const(n) if self.fp => {
                let bits = n.to_string().parse::<f64>().map_err(|e| e.to_string())?.to_bits();
                format!("((_ to_fp 11 53) #x{bits:016x})")
            }
            NumExpr::Const(n) if *n < 0 => format!("(- {})", n.unsigned_abs()),
            NumExpr::Const(n) => n.to_string(),
            NumExpr::Var(name) => return lookup(env, name, Type::Number),
            NumExpr::Neg(value) => {
                let op = if self.fp { "fp.neg" } else { "-" };
                format!("({op} {})", self.number(value, env)?)
            }
            NumExpr::Add(a, b)
            | NumExpr::Sub(a, b)
            | NumExpr::Mul(a, b)
            | NumExpr::Div { left: a, right: b, .. } => {
                let op = match (self.fp, expr) {
                    (true, NumExpr::Add(..)) => "fp.add RNE",
                    (true, NumExpr::Sub(..)) => "fp.sub RNE",
                    (true, NumExpr::Mul(..)) => "fp.mul RNE",
                    (true, _) => "fp.div RNE",
                    (false, NumExpr::Add(..)) => "+",
                    (false, NumExpr::Sub(..)) => "-",
                    (false, NumExpr::Mul(..)) => "*",
                    (false, _) => return Err("real polynomial mode excludes division".to_owned()),
                };
                format!("({op} {} {})", self.number(a, env)?, self.number(b, env)?)
            }
            NumExpr::Ite { cond, then_value, else_value } => format!(
                "(ite {} {} {})",
                self.boolean(cond, env)?,
                self.number(then_value, env)?,
                self.number(else_value, env)?
            ),
            _ => return Err("unsupported numeric operation in SMT mode".to_owned()),
        };
        self.define(Type::Number, Some(&term))
    }

    fn boolean(&mut self, expr: &BoolExpr, env: &Env) -> Result<String> {
        let term = match expr {
            BoolExpr::Call { name, args, .. } if self.fp => {
                match (name.as_str(), args.as_slice()) {
                    ("Number.isNaN", [Expr::Num(x)]) => {
                        format!("(fp.isNaN {})", self.number(x, env)?)
                    }
                    ("Number.isFinite", [Expr::Num(x)]) => {
                        let v = self.number(x, env)?;
                        format!("(not (or (fp.isInfinite {v}) (fp.isNaN {v})))")
                    }
                    ("Object.is", [Expr::Num(a), Expr::Num(b)]) => {
                        format!("(= {} {})", self.number(a, env)?, self.number(b, env)?)
                    }
                    _ => return Err("unsupported IEEE-754 predicate".to_owned()),
                }
            }
            BoolExpr::DynamicIndex { name, index, .. } if name.awaits == 0 => {
                let array = lookup(env, &name.value, Type::BooleanArray)?;
                let slot = self.checked_index(&name.value, index, env)?;
                format!("(select {array} {slot})")
            }
            BoolExpr::True => return Ok("true".to_owned()),
            BoolExpr::False => return Ok("false".to_owned()),
            BoolExpr::Var(name) => return lookup(env, name, Type::Boolean),
            BoolExpr::Not(a) => format!("(not {})", self.boolean(a, env)?),
            BoolExpr::And(a, b)
            | BoolExpr::Or(a, b)
            | BoolExpr::Iff(a, b)
            | BoolExpr::Implies(a, b) => {
                let op = match expr {
                    BoolExpr::And(..) => "and",
                    BoolExpr::Or(..) => "or",
                    BoolExpr::Iff(..) => "=",
                    _ => "=>",
                };
                format!("({op} {} {})", self.boolean(a, env)?, self.boolean(b, env)?)
            }
            BoolExpr::Compare(op, a, b) => {
                let rel = match (self.fp, op) {
                    (true, CmpOp::Eq | CmpOp::Ne) => "fp.eq",
                    (true, CmpOp::Lt) => "fp.lt",
                    (true, CmpOp::Le) => "fp.leq",
                    (true, CmpOp::Gt) => "fp.gt",
                    (true, CmpOp::Ge) => "fp.geq",
                    (false, CmpOp::Eq | CmpOp::Ne) => "=",
                    (false, CmpOp::Lt) => "<",
                    (false, CmpOp::Le) => "<=",
                    (false, CmpOp::Gt) => ">",
                    (false, CmpOp::Ge) => ">=",
                };
                let test = format!("({rel} {} {})", self.number(a, env)?, self.number(b, env)?);
                if *op == CmpOp::Ne { format!("(not {test})") } else { test }
            }
            BoolExpr::Ite { cond, then_value, else_value } => format!(
                "(ite {} {} {})",
                self.boolean(cond, env)?,
                self.boolean(then_value, env)?,
                self.boolean(else_value, env)?
            ),
            _ => return Err("unsupported boolean operation in SMT mode".to_owned()),
        };
        self.define(Type::Boolean, Some(&term))
    }

    fn value(&mut self, expr: &Expr, env: &Env) -> Result<(Type, String)> {
        match expr {
            Expr::Num(n) => Ok((Type::Number, self.number(n, env)?)),
            Expr::Bool(b) => Ok((Type::Boolean, self.boolean(b, env)?)),
            Expr::Var(name) => env.get(name).cloned().ok_or_else(|| format!("unbound {name}")),
            _ => Err("SMT mode requires scalar expressions without calls".to_owned()),
        }
    }

    // Prove initiation in the incoming state, then forget exactly the variables
    // written in the loop. A fresh head covers every reachable iteration.
    fn induction(&mut self, stmt: &Stmt, mut head: Env, guard: &str) -> Result<Vec<Path>> {
        let Stmt::While { cond, invariant_clauses, decreases, body, first_var, .. } = stmt else {
            return Err("expected loop".to_owned());
        };
        if invariant_clauses.is_empty() {
            return Err("SMT loops require @invariant".to_owned());
        }
        if self.function.total && decreases.is_none() {
            return Err("@total SMT loops require @decreases".to_owned());
        }
        for (clause, _) in invariant_clauses {
            let init = self.boolean(clause, &head)?;
            self.failures.push(format!("(and {guard} (not {init}))"));
        }
        for name in crate::vc::assigned_vars(body) {
            if let Some((ty, symbol)) = head.get_mut(&name) {
                *symbol = self.define(*ty, None)?;
                if matches!(ty, Type::NumberArray | Type::BooleanArray) {
                    head.insert(
                        format!("#length:{name}"),
                        (Type::Number, self.define(Type::Number, None)?),
                    );
                }
            }
        }
        let mut active = guard.to_owned();
        // Definedness of the invariants is checked at entry and on back edges.
        // Assume it together with the predicate at the arbitrary head.
        for (clause, _) in invariant_clauses {
            self.guard.clone_from(&active);
            let start = self.failures.len();
            let inv = self.boolean(clause, &head)?;
            let checks = self.failures.split_off(start);
            for invalid in checks {
                active =
                    self.define(Type::Boolean, Some(&format!("(and {active} (not {invalid}))")))?;
            }
            active = self.define(Type::Boolean, Some(&format!("(and {active} {inv})")))?;
        }
        self.guard.clone_from(&active);
        let mut test = self.boolean(cond, &head)?;
        if let Some(first) = first_var {
            let flag = lookup(&head, first, Type::Boolean)?;
            test = format!("(or {flag} {test})");
        }
        let exit = self.define(Type::Boolean, Some(&format!("(and {active} (not {test}))")))?;
        let enter = self.define(Type::Boolean, Some(&format!("(and {active} {test})")))?;
        self.guard.clone_from(&enter);
        let before = decreases.as_ref().map(|rank| self.number(rank, &head)).transpose()?;
        if let Some(rank) = &before {
            let nonnegative = if self.fp {
                format!("(and (not (fp.isInfinite {rank})) (fp.geq {rank} (_ +zero 11 53)))")
            } else {
                format!("(>= {rank} 0)")
            };
            self.failures.push(format!("(and {enter} (not {nonnegative}))"));
        }
        self.loops.push(Transfers::default());
        let normal = self.execute(body, vec![(head.clone(), enter)])?;
        let Transfers { mut exits, back_edges } = self.loops.pop().ok_or("missing SMT loop")?;
        for (env, path) in normal.into_iter().chain(back_edges) {
            self.guard.clone_from(&path);
            for (clause, _) in invariant_clauses {
                let preserved = self.boolean(clause, &env)?;
                self.failures.push(format!("(and {path} (not {preserved}))"));
            }
            if let (Some(rank), Some(old)) = (decreases, &before) {
                let new = self.number(rank, &env)?;
                // Strict descent suffices on the finite binary64 domain. Real
                // measures need a uniform positive step to rule out halving.
                let progress = if self.fp {
                    format!("(fp.lt {new} {old})")
                } else {
                    format!("(<= {new} (- {old} 1))")
                };
                self.failures.push(format!("(and {path} (not {progress}))"));
            }
        }
        // The runtime emitter checks the invariant on break as well.
        for (env, path) in &mut exits {
            self.guard.clone_from(path);
            for (clause, _) in invariant_clauses {
                let preserved = self.boolean(clause, env)?;
                self.failures.push(format!("(and {path} (not {preserved}))"));
            }
            env.retain(|name, _| head.contains_key(name));
        }
        exits.push((head, exit));
        Ok(exits)
    }

    fn execute(
        &mut self,
        body: &[Stmt],
        mut paths: Vec<(Env, String)>,
    ) -> Result<Vec<(Env, String)>> {
        for stmt in body {
            let mut next = Vec::new();
            for (mut env, guard) in paths {
                self.guard.clone_from(&guard);
                match stmt {
                    Stmt::Let { name, ty: Some(ty), value } if matches!((ty,value),(Type::NumberArray,Expr::Array(v)) | (Type::BooleanArray,Expr::BoolArray(v)) if v.is_empty()) =>
                    {
                        if env.contains_key(name) {
                            return Err("shadowed heap array".to_owned());
                        }
                        env.insert(name.clone(), (*ty, self.define(*ty, None)?));
                        env.insert(format!("#length:{name}"), (Type::Number, "0".to_owned()));
                    }
                    Stmt::ArrayPush { name, value, destination: None }
                    | Stmt::AssignDynamicIndex { name, value, .. }
                        if name.awaits == 0 =>
                    {
                        let (ty, array) =
                            env.get(&name.value).cloned().ok_or("missing SMT array")?;
                        let (item, val) = self.value(value, &env)?;
                        if !matches!(
                            (ty, item),
                            (Type::NumberArray, Type::Number) | (Type::BooleanArray, Type::Boolean)
                        ) {
                            return Err("invalid SMT array element".to_owned());
                        }
                        let slot = if let Stmt::AssignDynamicIndex { index, .. } = stmt {
                            self.checked_index(&name.value, index, &env)?
                        } else {
                            let key = format!("#length:{}", name.value);
                            let size = lookup(&env, &key, Type::Number)?;
                            let next = self.define(Type::Number, Some(&format!("(+ {size} 1)")))?;
                            env.insert(key, (Type::Number, next));
                            size
                        };
                        let updated =
                            self.define(ty, Some(&format!("(store {array} {slot} {val})")))?;
                        env.insert(name.value.clone(), (ty, updated));
                    }
                    Stmt::While { .. } => {
                        next.extend(self.induction(stmt, env, &guard)?);
                        continue;
                    }
                    Stmt::Break | Stmt::Continue | Stmt::Jump { .. } => {
                        let (depth, breaking) = match stmt {
                            Stmt::Jump { depth, breaking } => (*depth, *breaking),
                            _ => (0, matches!(stmt, Stmt::Break)),
                        };
                        let frame = self
                            .loops
                            .iter_mut()
                            .rev()
                            .nth(depth)
                            .ok_or("missing SMT jump target")?;
                        if breaking {
                            frame.exits.push((env, guard));
                        } else {
                            frame.back_edges.push((env, guard));
                        }
                        continue;
                    }
                    Stmt::If { cond, then_branch, else_branch } => {
                        let test = self.boolean(cond, &env)?;
                        for (branch, condition) in
                            [(then_branch, test.clone()), (else_branch, format!("(not {test})"))]
                        {
                            let active = self.define(
                                Type::Boolean,
                                Some(&format!("(and {guard} {condition})")),
                            )?;
                            next.extend(self.execute(branch, vec![(env.clone(), active)])?);
                        }
                        continue;
                    }
                    Stmt::Block(stmts) => {
                        next.extend(self.execute(stmts, vec![(env, guard)])?);
                        continue;
                    }
                    Stmt::Let { name, value, .. } | Stmt::Assign { name, value } => {
                        if matches!(stmt, Stmt::Let { .. }) == env.contains_key(name) {
                            return Err(format!("invalid or shadowed SMT binding {name}"));
                        }
                        let value = self.value(value, &env)?;
                        if !matches!(value.0, Type::Boolean | Type::Number) {
                            return Err("unsupported SMT array alias".to_owned());
                        }
                        env.insert(name.clone(), value);
                    }
                    Stmt::Assert(clause, _) => {
                        let goal = self.boolean(clause, &env)?;
                        self.failures.push(format!("(and {guard} (not {goal}))"));
                    }
                    Stmt::Return(Some(value), _) => {
                        let result = self.value(value, &env)?;
                        if result.0 != self.function.return_type {
                            return Err("SMT return type mismatch".to_owned());
                        }
                        env.insert("result".to_owned(), result);
                        for clause in &self.function.ensures {
                            let goal = self.boolean(clause, &env)?;
                            self.failures.push(format!("(and {guard} (not {goal}))"));
                        }
                        continue;
                    }
                    _ => {
                        return Err("unsupported SMT statement".to_owned());
                    }
                }
                next.push((env, guard));
            }
            if next.len() > 256 {
                return Err("too many SMT paths".to_owned());
            }
            paths = next;
        }
        Ok(paths)
    }

    fn run(&mut self) -> Result<()> {
        let f = self.function;
        if f.is_async || !f.signals.is_empty() || f.decreases.is_some() || f.ensures.is_empty() {
            return Err("SMT mode requires synchronous scalar functions with @ensures".to_owned());
        }
        let mut env = Env::new();
        for p in &f.params {
            if !matches!(p.ty, Type::Number | Type::Boolean) {
                return Err("SMT parameters must be scalar".to_owned());
            }
            let symbol = self.define(p.ty, None)?;
            env.insert(p.name.clone(), (p.ty, symbol.clone()));
            env.insert(format!("old({})", p.name), (p.ty, symbol));
        }
        for clause in &f.requires {
            let condition = self.boolean(clause, &env)?;
            let _ = writeln!(self.script, "(assert {condition})");
        }
        if !self.execute(&f.body, vec![(env, "true".to_owned())])?.is_empty()
            || self.failures.is_empty()
        {
            return Err("SMT paths must all return a scalar".to_owned());
        }
        let _ = writeln!(self.script, "(assert (or {}))\n(check-sat)", self.failures.join(" "));
        solve(&self.script)
    }
}

fn lookup(env: &Env, name: &str, ty: Type) -> Result<String> {
    env.get(name)
        .filter(|(kind, _)| *kind == ty)
        .map(|(_, value)| value.clone())
        .ok_or_else(|| format!("invalid SMT operand {name}"))
}

pub fn verify(function: &Function) -> FunctionReport {
    let fp = function.arithmetic == Arithmetic::Ieee754;
    let logic = if function.arithmetic == Arithmetic::Collections {
        "ALL"
    } else if fp {
        "QF_FP"
    } else if function.heap {
        "ALL"
    } else {
        "QF_NRA"
    };
    let mut query = Query {
        function,
        fp,
        script: format!("(set-option :timeout 8000)\n(set-logic {logic})\n"),
        failures: Vec::new(),
        symbols: 0,
        loops: Vec::new(),
        guard: "true".to_owned(),
    };
    let error = if function.arithmetic == Arithmetic::Collections {
        function
            .collection_query
            .as_deref()
            .ok_or_else(|| "missing collection query".to_owned())
            .and_then(|queries| {
                if queries.is_empty() {
                    return Err("empty collection proof".to_owned());
                }
                queries.iter().try_for_each(|q| solve(q))
            })
            .err()
    } else {
        query.run().err()
    };
    let span = function.span;
    FunctionReport {
        name: function.name.clone(),
        module_path: function.module_path.clone(),
        source_name: function.source_name.clone(),
        source_hash: function.source_hash.clone(),
        span,
        status: if error.is_none() { FunctionStatus::Verified } else { FunctionStatus::Failed },
        obligations: vec![ObligationReport {
            name: "smt".to_owned(),
            line: span.line,
            column: span.column,
            span,
            clause_span: None,
            clause_module_path: None,
            goal: format!("{logic} assertions, loop obligations and postconditions"),
            context: Vec::new(),
            proved: error.is_none(),
            error: error.clone(),
        }],
        axioms: vec![format!("external Z3 decision procedure for {logic}")],
        warnings: Vec::new(),
        errors: error.into_iter().collect(),
    }
}
