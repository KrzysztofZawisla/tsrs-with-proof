//! Project loop-free scalar paths onto the entry arguments and result.
//! The projection is a candidate. Its printed text is parsed as a contract
//! and checked against the ordinary SMT execution before it is reported.
use super::{Arithmetic, BoolExpr, CmpOp, Expr, Function, NumExpr, Stmt, Type};
use std::collections::BTreeMap;

// Bound substitution and the depth of the generated contract parser input.
// Losing this optional candidate leaves the other proof obligations intact.
const MAX_TEXT: usize = 8192;
const MAX_PATHS: usize = 64;

#[derive(Clone, Default)]
struct Path {
    bindings: BTreeMap<String, String>,
    guard: String,
}

fn compact(term: String) -> Option<String> {
    (term.len() <= MAX_TEXT).then_some(term)
}

impl Path {
    fn number(&self, n: &NumExpr) -> Option<String> {
        use NumExpr as N;
        compact(match n {
            N::Var(name) => self.bindings.get(name)?.clone(),
            N::Const(n) => n.to_string(),
            N::Decimal(text) => text.clone(),
            N::Neg(a) => format!("(-{})", self.number(a)?),
            N::Add(a, b) | N::Sub(a, b) | N::Mul(a, b) | N::Div { left: a, right: b, .. } => {
                let op = match n {
                    N::Add(..) => "+",
                    N::Sub(..) => "-",
                    N::Mul(..) => "*",
                    _ => "/",
                };
                format!("({} {op} {})", self.number(a)?, self.number(b)?)
            }
            _ => return None,
        })
    }

    fn boolean(&self, b: &BoolExpr) -> Option<String> {
        use BoolExpr as B;
        compact(match b {
            B::Var(name) => self.bindings.get(name)?.clone(),
            B::True => "true".into(),
            B::False => "false".into(),
            B::Not(x) => format!("(!{})", self.boolean(x)?),
            B::And(a, b2) | B::Or(a, b2) | B::Implies(a, b2) | B::Iff(a, b2) => {
                let op = match b {
                    B::And(..) => "&&",
                    B::Or(..) => "||",
                    B::Implies(..) => "=>",
                    _ => "<=>",
                };
                format!("({} {op} {})", self.boolean(a)?, self.boolean(b2)?)
            }
            B::Compare(op, x, y) => {
                let op = match op {
                    CmpOp::Eq => "==",
                    CmpOp::Ne => "!=",
                    CmpOp::Lt => "<",
                    CmpOp::Le => "<=",
                    CmpOp::Gt => ">",
                    CmpOp::Ge => ">=",
                };
                format!("({} {op} {})", self.number(x)?, self.number(y)?)
            }
            B::Ite { cond, then_value, else_value } => {
                let test = self.boolean(cond)?;
                format!(
                    "(({test} && {}) || (!{test} && {}))",
                    self.boolean(then_value)?,
                    self.boolean(else_value)?
                )
            }
            B::Call { name, args, .. } => match (name.as_str(), args.as_slice()) {
                ("Number.isNaN", [Expr::Num(x)]) => {
                    let a = self.number(x)?;
                    format!("({a} != {a})")
                }
                ("Number.isFinite", [Expr::Num(x)]) => {
                    let a = self.number(x)?;
                    format!("(({a} - {a}) == 0)")
                }
                ("Object.is", [Expr::Num(x), Expr::Num(y)]) => {
                    same_value(&self.number(x)?, &self.number(y)?)
                }
                _ => return None,
            },
            _ => return None,
        })
    }

    fn branch(&mut self, cond: &BoolExpr) -> Option<Self> {
        let test = self.boolean(cond)?;
        let mut other = self.clone();
        other.guard = compact(format!("{}!{test} && ", self.guard))?;
        self.guard = compact(format!("{}{test} && ", self.guard))?;
        Some(other)
    }

    // Distribute arithmetic over guarded alternatives without moving an
    // operation across a branch (especially division in the IEEE model).
    fn numeric_paths(mut self, n: &NumExpr) -> Option<Vec<(Self, String)>> {
        use NumExpr as N;
        if let Some(text) = self.number(n) {
            return Some(vec![(self, text)]);
        }
        let mut paths = Vec::new();
        match n {
            N::Ite { cond, then_value, else_value } => {
                let other = self.branch(cond)?;
                paths = self.numeric_paths(then_value)?;
                paths.extend(other.numeric_paths(else_value)?);
            }
            N::Neg(value) => {
                for (p, x) in self.numeric_paths(value)? {
                    paths.push((p, compact(format!("(-{x})"))?));
                }
            }
            N::Add(a, b) | N::Sub(a, b) | N::Mul(a, b) | N::Div { left: a, right: b, .. } => {
                let op = match n {
                    N::Add(..) => "+",
                    N::Sub(..) => "-",
                    N::Mul(..) => "*",
                    _ => "/",
                };
                for (p, x) in self.numeric_paths(a)? {
                    for (q, y) in p.numeric_paths(b)? {
                        paths.push((q, compact(format!("({x} {op} {y})"))?));
                        if paths.len() > MAX_PATHS {
                            return None;
                        }
                    }
                }
            }
            _ => return None,
        }
        (paths.len() <= MAX_PATHS).then_some(paths)
    }

    fn alternatives(self, expr: &Expr) -> Option<Vec<(Self, String)>> {
        let value = match expr {
            Expr::Var(name) => self.bindings.get(name)?.clone(),
            Expr::Num(x) => return self.numeric_paths(x),
            Expr::Bool(x) => self.boolean(x)?,
            _ => return None,
        };
        Some(vec![(self, value)])
    }
}

// IEEE equality alone drops NaN and identifies the two zeros. Division
// distinguishes signed zeros without changing the order of arithmetic.
fn same_value(a: &str, b: &str) -> String {
    format!(
        "((({a} == {b}) && (({a} != 0) || ((1 / {a}) == (1 / {b})))) || (({a} != {a}) && ({b} != {b})))"
    )
}

fn walk(
    f: &Function,
    body: &[Stmt],
    mut paths: Vec<Path>,
    exits: &mut Vec<String>,
) -> Option<Vec<Path>> {
    for stmt in body {
        let mut next = Vec::new();
        for mut path in paths {
            match stmt {
                Stmt::If { cond, then_branch, else_branch } => {
                    let other = path.branch(cond)?;
                    next.extend(walk(f, then_branch, vec![path], exits)?);
                    next.extend(walk(f, else_branch, vec![other], exits)?);
                }
                Stmt::Block(block) => next.extend(walk(f, block, vec![path], exits)?),
                Stmt::Let { name, value, .. } | Stmt::Assign { name, value } => {
                    for (mut p, v) in path.alternatives(value)? {
                        p.bindings.insert(name.clone(), v);
                        next.push(p);
                    }
                }
                Stmt::Return(Some(expr), _) => {
                    for (p, v) in path.alternatives(expr)? {
                        let goal = match f.return_type {
                            Type::Number if f.arithmetic == Arithmetic::Ieee754 => {
                                same_value("result", &v)
                            }
                            Type::Number => format!("(result == {v})"),
                            Type::Boolean => format!("(result <=> {v})"),
                            _ => return None,
                        };
                        exits.push(compact(format!("({}{goal})", p.guard))?);
                    }
                }
                // Assertions are proved separately and are never premises.
                Stmt::Assert(..) => next.push(path),
                _ => return None,
            }
            if next.len() + exits.len() > MAX_PATHS {
                return None;
            }
        }
        paths = next;
    }
    Some(paths)
}

pub(super) fn derive(f: &Function) -> Option<(String, BoolExpr)> {
    if !f.ensures.is_empty() || f.heap {
        return None;
    }
    let mut entry = Path::default();
    for p in &f.params {
        entry.bindings.insert(p.name.clone(), format!("old({})", p.name));
    }
    let mut exits = Vec::new();
    if !walk(f, &f.body, vec![entry], &mut exits)?.is_empty() || exits.is_empty() {
        return None;
    }
    let text = compact(exits.join(" || "))?;
    let mut depth = 0;
    for b in text.bytes() {
        if b == b'(' {
            depth += 1;
        } else if b == b')' {
            depth -= 1;
        }
        if depth > 32 {
            return None;
        }
    }
    let formula = crate::contracts::parse_formula(&text).ok()?;
    Some((text, formula))
}
