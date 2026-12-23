//! Optional external decision procedure for functions with inductive loop invariants.
//! Only generated identifiers reach SMT-LIB. Rechecking always invokes Z3.
mod analysis;
mod heap_product;
mod local_heap;
pub mod proxy_product;
mod schedule_product;
thread_local! {static OBSERVE:std::cell::Cell<bool>=const{std::cell::Cell::new(false)};}
pub struct Recording(bool);
impl Drop for Recording {
    fn drop(&mut self) {
        OBSERVE.set(self.0);
    }
}
pub fn record(enabled: bool) -> Recording {
    Recording(OBSERVE.replace(enabled))
}
pub fn recording() -> bool {
    OBSERVE.get()
}
mod loops;
mod relation;
pub use analysis::{compare_programs, mutation_result, strength, suggest};

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::io::Write as _;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

use crate::ir::{Arithmetic, BoolExpr, CmpOp, Expr, Function, NumExpr, Stmt, Type};
use crate::vc::{FunctionReport, FunctionStatus, ObligationReport};

// Both scalar and boxed collection numbers use binary64 round-to-nearest,
// ties-to-even. Never apply this to mathematical reals or integer indices.
#[derive(Clone, Copy)]
pub enum Binary64 {
    Add,
    Sub,
    Mul,
    Div,
    Lt,
    Le,
    Gt,
    Ge,
    Eq,
}
impl Binary64 {
    pub fn apply(self, a: &str, b: &str) -> String {
        let op = match self {
            Self::Add => "add RNE",
            Self::Sub => "sub RNE",
            Self::Mul => "mul RNE",
            Self::Div => "div RNE",
            Self::Lt => "lt",
            Self::Le => "leq",
            Self::Gt => "gt",
            Self::Ge => "geq",
            Self::Eq => "eq",
        };
        format!("(fp.{op} {a} {b})")
    }
}
type Env = BTreeMap<String, (Type, String)>;
type Result<T> = std::result::Result<T, String>;

fn run_z3(query: &str) -> Result<String> {
    let limits = crate::quality::limits();
    if limits.timeout == 0 {
        return Err("Z3 wall time budget exhausted".into());
    }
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
        if let Some(mb) = limits.memory {
            native.arg(format!("-memory:{mb}"));
        }
        native
    };
    let mut child = command
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .map_err(|e| format!("cannot start Z3: {e}"))?;
    let mut pipe = child.stdout.take().ok_or("missing Z3 output")?;
    let reader = std::thread::spawn(move || {
        use std::io::Read as _;
        let mut bytes = Vec::new();
        pipe.by_ref().take(2_000_000).read_to_end(&mut bytes)?;
        Ok::<_, std::io::Error>(bytes)
    });
    let start = Instant::now();
    let mut input = child.stdin.take().ok_or("missing Z3 input")?;
    let bytes = if let Some(mb) = limits.memory {
        format!("(set-option :memory_max_size {mb})\n{query}").into_bytes()
    } else {
        query.as_bytes().to_vec()
    };
    let writer = std::thread::spawn(move || input.write_all(&bytes));
    loop {
        match child.try_wait() {
            Ok(Some(_)) => break,
            Ok(None) if start.elapsed() < Duration::from_millis(limits.timeout) => {
                std::thread::sleep(Duration::from_millis(10));
            }
            _ => {
                let _ = child.kill();
                let _ = child.wait();
                return Err(
                    "Z3 timed out or stopped responding (per-request wall time budget)".to_owned()
                );
            }
        }
    }
    let output = child.wait_with_output().map_err(|e| e.to_string())?;
    if !output.status.success() || !matches!(writer.join(), Ok(Ok(()))) {
        return Err("Z3 failed to process the verification condition".to_owned());
    }
    let bytes = reader.join().map_err(|_| "Z3 output reader failed")?.map_err(|e| e.to_string())?;
    String::from_utf8(bytes).map(|s| s.trim().to_owned()).map_err(|_| "invalid Z3 response".into())
}

// Labels never become SMT identifiers. Only lowerer-generated terms are queried.
pub fn watch(script: &mut String, label: &str, term: &str) {
    if label.chars().all(|c| c.is_alphanumeric() || "_$.[]".contains(c)) {
        let _ = writeln!(script, ";@watch {label} {term}");
    }
}

fn display_value(raw: &str) -> String {
    let raw = raw.trim();
    if let Some(id) = raw.strip_prefix("(obj ").and_then(|v| v.strip_suffix(')')) {
        return format!("object#{id}");
    }
    let value = raw.strip_prefix("(num ").and_then(|v| v.strip_suffix(')')).unwrap_or(raw);
    match value {
        _ if value.starts_with("(- ")
            && value.ends_with(')')
            && value[3..value.len() - 1].bytes().all(|b| b.is_ascii_digit() || b == b'.') =>
        {
            format!("-{}", &value[3..value.len() - 1])
        }
        "undef" => "undefined".into(),
        "nil" => "null".into(),
        "hole" => "<absent>".into(),
        "(bit true)" => "true".into(),
        "(bit false)" => "false".into(),
        "(_ +zero 11 53)" => "0".into(),
        "(_ -zero 11 53)" => "-0".into(),
        "(_ +oo 11 53)" => "Infinity".into(),
        "(_ -oo 11 53)" => "-Infinity".into(),
        "(_ NaN 11 53)" => "NaN".into(),
        _ => {
            if let Some(bits) = value.strip_prefix("(fp ").and_then(|s| s.strip_suffix(')')) {
                let mut words = bits.split_whitespace();
                let mut next = || {
                    let w = words.next()?;
                    if let Some(h) = w.strip_prefix("#x") {
                        u64::from_str_radix(h, 16).ok()
                    } else {
                        u64::from_str_radix(w.strip_prefix("#b")?, 2).ok()
                    }
                };
                if let (Some(sign), Some(exp), Some(frac)) = (next(), next(), next()) {
                    return f64::from_bits((sign << 63) | (exp << 52) | frac).to_string();
                }
            }
            if let Some(text) = value.strip_prefix("(txt \"").and_then(|s| s.strip_suffix("\")"))
                && let Ok(units) = text
                    .as_bytes()
                    .as_chunks::<4>()
                    .0
                    .iter()
                    .map(|u| u16::from_str_radix(std::str::from_utf8(u).unwrap_or(""), 16))
                    .collect::<std::result::Result<Vec<_>, _>>()
                && text.len() == units.len() * 4
                && let Ok(s) = String::from_utf16(&units)
            {
                return format!("{s:?}");
            }
            value.to_owned()
        }
    }
}

pub fn full_heap() -> bool {
    std::env::var("TSRS_PROOF_HEAP").as_deref() == Ok("full")
}

fn witness(query: &str) -> Option<String> {
    let mut request =
        query.replace("(set-option :produce-models false)", "(set-option :produce-models true)");
    // The preprocessing tactic used for validity can make model conversion
    // stall on nested conditional stores. Ask the standard solver for the
    // same assertion, and report values only after a fresh sat response.
    if query.contains(";@schedule ") {
        request = request.replace(
            "(check-sat-using (then simplify solve-eqs elim-term-ite simplify smt))",
            "(check-sat)",
        );
    }
    let full = full_heap()
        && (query.contains("(declare-const h0 Heap)") || query.contains("(define-fun h0 () Heap"));
    let mut labels = Vec::new();
    for line in query.lines().filter_map(|s| s.strip_prefix(";@watch ")).take(if full {
        usize::MAX
    } else {
        64
    }) {
        let (label, term) = line.split_once(' ')?;
        let _ = writeln!(request, "\n(echo \"@value\")\n(get-value ({term}))");
        labels.push((label, term));
    }
    if full {
        // Preserve the model's total array defaults, stores and auxiliary
        // interpretations. A projection alone cannot express an open heap.
        request.push_str("\n(echo \"@heap\")\n(get-value (h0 s0 links0 order0))\n(get-model)\n");
    } else if labels.is_empty() {
        return None;
    }
    let response = run_z3(&request).ok()?;
    let (observations, model) =
        if full { response.split_once("@heap")? } else { (response.as_str(), "") };
    let mut parts = observations.split("@value");
    if parts.next()?.trim() != "sat" {
        return None;
    }
    let mut values = Vec::new();
    for (label, term) in labels {
        let pair = parts.next()?.trim().strip_prefix("((")?.strip_suffix("))")?;
        let value = if let Some(v) = pair.strip_prefix(term) {
            v
        } else {
            // Z3 can pretty-print a complex selector over multiple lines.
            let mut depth = 0;
            let end = pair.char_indices().find_map(|(i, c)| {
                match c {
                    '(' => depth += 1,
                    ')' => depth -= 1,
                    _ => {}
                }
                (depth == 0 && c.is_whitespace()).then_some(i)
            })?;
            &pair[end..]
        };
        if label == "result" && value.trim() == "hole" {
            continue;
        }
        values.push(format!("{label} = {}", display_value(value)));
    }
    if full {
        values.push(format!("SMT heap and interpretations\n{}", model.trim()));
    }
    Some(values.join(", "))
}

fn solve(query: &str, warnings: &mut Vec<String>) -> Result<()> {
    decide(query, warnings, true)
}

// A speculative correspondence can fail without yielding a counterexample.
// Only project an SMT model for a definitive failure.
fn decide(query: &str, warnings: &mut Vec<String>, report: bool) -> Result<()> {
    // A reset separates the two obligations while sharing process startup.
    // The second query includes only the declarations and entry premises.
    let combined = query.split_once(";@entry ").map(|(prefix, rest)| {
        let path = rest.lines().next().unwrap_or("false");
        format!("{query}\n(reset)\n{prefix}(assert {path})\n(check-sat)")
    });
    let response = run_z3(combined.as_deref().unwrap_or(query))?;
    let mut results = response.split_whitespace();
    match results.next().unwrap_or("") {
        "unsat" => {}
        "sat" => {
            let model = report
                .then(|| witness(query))
                .flatten()
                .map_or_else(String::new, |v| format!(" (SMT model: {v})"));
            return Err(format!("Z3 found a counterexample{model}"));
        }
        "unknown" => return Err("Z3 returned unknown".into()),
        _ => return Err("invalid Z3 response".into()),
    }
    if combined.is_some() {
        match results.next().unwrap_or("") {
            "unsat" => return Err("vacuous proof: inconsistent entry assumptions".into()),
            "sat" => {}
            "unknown" => warnings.push("Z3 could not establish entry feasibility".into()),
            _ => return Err("invalid Z3 entry response".into()),
        }
    }
    if results.next().is_some() {
        return Err("unexpected extra Z3 response".into());
    }
    Ok(())
}

type Path = (Env, String);

#[derive(Default, Clone)]
struct Transfers {
    exits: Vec<Path>,
    back_edges: Vec<Path>,
}

#[derive(Clone, Eq, PartialEq, Ord, PartialOrd)]
enum Candidate {
    Relation(String),
    Projection(String),
}

#[derive(Clone)]
struct Query<'a> {
    function: &'a Function,
    fp: bool,
    script: String,
    failures: Vec<String>,
    symbols: usize,
    loops: Vec<Transfers>,
    guard: String,
    inferred: Vec<String>,
    candidates: BTreeMap<Candidate, Vec<String>>,
    assertions: BTreeMap<(u32, u32), Vec<String>>,
    returns: Vec<(String, String)>,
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
                let x = self.number(a, env)?;
                let y = self.number(b, env)?;
                let (fp, real) = match expr {
                    NumExpr::Add(..) => (Binary64::Add, "+"),
                    NumExpr::Sub(..) => (Binary64::Sub, "-"),
                    NumExpr::Mul(..) => (Binary64::Mul, "*"),
                    _ if self.fp => (Binary64::Div, "/"),
                    _ => return Err("real polynomial mode excludes division".into()),
                };
                if self.fp { fp.apply(&x, &y) } else { format!("({real} {x} {y})") }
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
                if self.fp {
                    let rel = match op {
                        CmpOp::Eq | CmpOp::Ne => Binary64::Eq,
                        CmpOp::Lt => Binary64::Lt,
                        CmpOp::Le => Binary64::Le,
                        CmpOp::Gt => Binary64::Gt,
                        CmpOp::Ge => Binary64::Ge,
                    };
                    let test = rel.apply(&self.number(a, env)?, &self.number(b, env)?);
                    return self.define(
                        Type::Boolean,
                        Some(&if *op == CmpOp::Ne { format!("(not {test})") } else { test }),
                    );
                }
                let rel = match op {
                    CmpOp::Eq | CmpOp::Ne => "=",
                    CmpOp::Lt => "<",
                    CmpOp::Le => "<=",
                    CmpOp::Gt => ">",
                    CmpOp::Ge => ">=",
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
        let Stmt::While { cond, invariant_clauses, decreases, body, first_var, span, .. } = stmt
        else {
            return Err("expected loop".to_owned());
        };
        // A candidate is just another obligation, including on continue and break.
        let mut inferred = Vec::new();
        let mut rank = None;
        let assigned = crate::vc::assigned_vars(body);
        if first_var.is_none()
            && let BoolExpr::Compare(op, left, right) = cond
            && matches!(op, CmpOp::Lt | CmpOp::Le | CmpOp::Gt | CmpOp::Ge)
        {
            let (lo, hi) =
                if matches!(op, CmpOp::Lt | CmpOp::Le) { (left, right) } else { (right, left) };
            // Freeze each modified endpoint in the incoming environment.
            // These names cannot be constructed by a source-level binding.
            let mut labels = Vec::new();
            for (endpoint, up) in [(lo, true), (hi, false)] {
                match &**endpoint {
                    NumExpr::Var(name) => {
                        labels.push(name.clone());
                        if invariant_clauses.is_empty() && assigned.contains(name) {
                            let before = lookup(&head, name, Type::Number)?;
                            let saved = format!("#entry:{}:{name}", self.symbols);
                            head.insert(saved.clone(), (Type::Number, before));
                            let (cmp, sign) =
                                if up { (CmpOp::Ge, ">=") } else { (CmpOp::Le, "<=") };
                            inferred.push((
                                BoolExpr::Compare(
                                    cmp,
                                    endpoint.clone(),
                                    Box::new(NumExpr::Var(saved)),
                                ),
                                *span,
                            ));
                            self.inferred.push(format!(
                                "inferred and checked @invariant {name} {sign} loop-entry({name})"
                            ));
                        }
                    }
                    NumExpr::Const(n) => labels.push(n.to_string()),
                    _ => {}
                }
            }
            if self.function.total && decreases.is_none() && labels.len() == 2 {
                rank = Some(Box::new(NumExpr::Sub(hi.clone(), lo.clone())));
                self.inferred
                    .push(format!("inferred and checked @decreases {} - {}", labels[1], labels[0]));
            }
        }
        let decreases = if rank.is_some() { &rank } else { decreases };
        let invariant_clauses = if inferred.is_empty() { invariant_clauses } else { &inferred };
        if invariant_clauses.is_empty() {
            return Err("SMT loops require @invariant".into());
        }
        if self.function.total && decreases.is_none() {
            return Err("@total SMT loops require @decreases".to_owned());
        }
        for (clause, _) in invariant_clauses {
            let init = self.boolean(clause, &head)?;
            self.failures.push(format!("(and {guard} (not {init}))"));
        }
        for name in assigned {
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
                    Stmt::Assert(clause, span) => {
                        self.assertions
                            .entry((span.line, span.column))
                            .or_default()
                            .push(guard.clone());
                        let goal = self.boolean(clause, &env)?;
                        self.failures.push(format!("(and {guard} (not {goal}))"));
                    }
                    Stmt::Return(Some(value), _) => {
                        let result = self.value(value, &env)?;
                        if result.0 != self.function.return_type {
                            return Err("SMT return type mismatch".to_owned());
                        }
                        if guard == "true" {
                            watch(&mut self.script, "result", &result.1);
                        }
                        if self.function.ensures.is_empty() {
                            self.returns.push((guard.clone(), result.1.clone()));
                            self.observe_return(&env, &guard, &result.1)?;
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

    // One violation query per template, disjoining all return paths.
    // Candidate goals are never added as assumptions, even for later goals.
    fn observe_return(&mut self, env: &Env, guard: &str, result: &str) -> Result<()> {
        let ty = self.function.return_type;
        let mut candidates = Vec::new();
        if ty == Type::Number {
            candidates
                .push(("0".to_owned(), if self.fp { "(_ +zero 11 53)" } else { "0" }.to_owned()));
        } else if ty == Type::Boolean {
            candidates.extend([("true".into(), "true".into()), ("false".into(), "false".into())]);
        } else {
            return Err("expected scalar result for inference".into());
        }
        for p in &self.function.params {
            if p.ty == ty {
                let name = format!("old({})", p.name);
                let value = lookup(env, &name, ty)?;
                candidates.push((name, value));
            }
        }
        for (name, v) in candidates {
            let forms = if ty == Type::Boolean {
                &[("==", "=")][..]
            } else if self.fp {
                &[("==", "fp.eq"), (">=", "fp.geq"), ("<=", "fp.leq")]
            } else {
                &[("==", "="), (">=", ">="), ("<=", "<=")]
            };
            for &(label, op) in forms {
                self.candidates
                    .entry(Candidate::Projection(format!("result {label} {name}")))
                    .or_default()
                    .push(format!("(and {guard} (not ({op} {result} {v})))"));
            }
        }
        Ok(())
    }

    // Test the derived contract against the union of all exits. The fresh
    // result appears only in the violation query, never as an assumption.
    fn infer_relation(&mut self, mut entry: Env) -> Result<()> {
        let Some((label, formula)) = relation::derive(self.function) else {
            return Ok(());
        };
        let ty = self.function.return_type;
        let result = self.define(ty, None)?;
        entry.insert("result".into(), (ty, result.clone()));
        let relation = self.boolean(&formula, &entry)?;
        let exits = self
            .returns
            .iter()
            .map(|(guard, value)| format!("(and {guard} (= {result} {value}))"))
            .collect::<Vec<_>>()
            .join(" ");
        self.candidates.insert(
            Candidate::Relation(label),
            vec![format!("(and (or {exits}) (not {relation}))")],
        );
        Ok(())
    }

    fn check_command(&self) -> &'static str {
        // Eliminate local SSA equalities before expanding binary64 operations.
        // A replayed relation can contain several copies of the same division.
        if self.fp {
            "(check-sat-using (then simplify solve-eqs simplify smt))"
        } else {
            "(check-sat)"
        }
    }

    fn check_paths(&mut self, warnings: &mut Vec<String>) -> Result<()> {
        let infer = self.function.ensures.is_empty();
        if infer && self.candidates.is_empty() {
            return Err("no return paths for inference".into());
        }
        let mut batch = self.script.clone();
        let check = self.check_command();
        if infer {
            let _ = writeln!(
                batch,
                "(push 1)\n(assert (or {}))\n{check}\n(pop 1)",
                self.returns.iter().map(|(guard, _)| guard.as_str()).collect::<Vec<_>>().join(" ")
            );
        }
        let has_relation = self.candidates.keys().any(|c| matches!(c, Candidate::Relation(_)));
        let probes = self.assertions.values().map(|paths| (false, paths)).chain(
            self.candidates.iter().map(|(c, paths)| (matches!(c, Candidate::Projection(_)), paths)),
        );
        for (projection, paths) in probes {
            // Avoid exhausting the process timeout looking for weaker facts
            // about an arbitrary floating-point operation. A timeout only
            // drops that suggestion. Final proofs always use the full budget.
            let check = if projection && has_relation && self.fp {
                "(check-sat-using (then simplify solve-eqs simplify (try-for smt 120)))"
            } else {
                check
            };
            let _ =
                writeln!(batch, "(push 1)\n(assert (or {}))\n{check}\n(pop 1)", paths.join(" "));
            if batch.len() > 2_000_000 {
                return Err("inference query too large".into());
            }
        }
        let response = run_z3(&batch)?;
        let mut lines = response.split_whitespace();
        if infer {
            match lines.next() {
                Some("sat") => {}
                Some("unsat") => {
                    return Err(
                        "vacuous inference: no reachable return under the entry assumptions".into(),
                    );
                }
                _ => return Err("could not establish a reachable return for inference".into()),
            }
        }
        for (line, column) in self.assertions.keys() {
            match lines.next() {
                Some("unsat") => warnings
                    .push(format!("vacuous assertion on an unreachable path at {line}:{column}")),
                Some("sat") => {}
                Some("unknown") => {
                    warnings.push(format!("unknown assertion reachability at {line}:{column}"));
                }
                _ => return Err("invalid reachability response".into()),
            }
        }
        let mut selected = !infer;
        for (Candidate::Relation(label) | Candidate::Projection(label), paths) in &self.candidates {
            match lines.next() {
                Some("unsat") => {
                    self.inferred.push(format!("inferred and checked @ensures {label}"));
                    self.failures.extend(paths.iter().cloned());
                    selected = true;
                }
                Some("sat" | "unknown") => {}
                _ => return Err("invalid Z3 inference response".into()),
            }
        }
        if lines.next().is_some() {
            return Err("unexpected extra inference response".into());
        }
        if !selected {
            return Err("no provable scalar postcondition, supply @ensures".into());
        }
        Ok(())
    }

    fn run(&mut self, warnings: &mut Vec<String>) -> Result<()> {
        let f = self.function;
        if f.is_async || !f.signals.is_empty() || f.decreases.is_some() {
            return Err("SMT mode requires synchronous scalar functions with @ensures".to_owned());
        }
        let mut env = Env::new();
        for p in &f.params {
            if !matches!(p.ty, Type::Number | Type::Boolean) {
                return Err("SMT parameters must be scalar".to_owned());
            }
            let symbol = self.define(p.ty, None)?;
            watch(&mut self.script, &p.name, &symbol);
            env.insert(p.name.clone(), (p.ty, symbol.clone()));
            env.insert(format!("old({})", p.name), (p.ty, symbol));
        }
        for clause in &f.requires {
            let condition = self.boolean(clause, &env)?;
            let _ = writeln!(self.script, "(assert {condition})");
        }
        if !f.requires.is_empty() {
            self.script.push_str(";@entry true\n");
        }
        let entry = f.ensures.is_empty().then(|| env.clone());
        if !self.execute(&f.body, vec![(env, "true".to_owned())])?.is_empty()
            || (self.failures.is_empty() && self.candidates.is_empty())
        {
            return Err("SMT paths must all return a scalar".to_owned());
        }
        if let Some(entry) = entry {
            self.infer_relation(entry)?;
        }
        if f.ensures.is_empty() || !self.assertions.is_empty() {
            self.check_paths(warnings)?;
        }
        let check = self.check_command();
        let _ = writeln!(self.script, "(assert (or {}))\n{check}", self.failures.join(" "));
        solve(&self.script, warnings)
    }
}

fn lookup(env: &Env, name: &str, ty: Type) -> Result<String> {
    env.get(name)
        .filter(|(kind, _)| *kind == ty)
        .map(|(_, value)| value.clone())
        .ok_or_else(|| format!("invalid SMT operand {name}"))
}

fn query_for(function: &Function) -> (Query<'_>, &'static str) {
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
    let query = Query {
        function,
        fp,
        script: format!("(set-option :timeout 8000)\n(set-logic {logic})\n"),
        failures: Vec::new(),
        symbols: 0,
        loops: Vec::new(),
        guard: "true".to_owned(),
        inferred: Vec::new(),
        candidates: BTreeMap::new(),
        assertions: BTreeMap::new(),
        returns: Vec::new(),
    };
    (query, logic)
}
pub fn verify(function: &Function) -> FunctionReport {
    let (mut query, logic) = query_for(function);
    let mut warnings = Vec::new();
    let error = if function.arithmetic == Arithmetic::Collections {
        function
            .collection_query
            .as_deref()
            .ok_or_else(|| "missing collection query".to_owned())
            .and_then(|queries| {
                if queries.is_empty() {
                    return Err("empty collection proof".to_owned());
                }
                if crate::quality::limits().jobs > 1 && queries.len() > 1 {
                    for result in crate::quality::parallel(queries, |q| {
                        let mut notes = Vec::new();
                        solve(q, &mut notes).map(|()| notes)
                    }) {
                        warnings.extend(result?);
                    }
                } else {
                    queries.iter().try_for_each(|q| solve(q, &mut warnings))?;
                }
                for q in queries {
                    for fact in q.lines().filter_map(|s| s.strip_prefix(";@inferred ")) {
                        warnings.push(format!("inferred and checked {fact}"));
                    }
                }
                Ok(())
            })
            .err()
    } else {
        query.run(&mut warnings).err()
    };
    if error.is_none() {
        warnings.extend(query.inferred);
    }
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
        warnings,
        errors: error.into_iter().collect(),
    }
}
