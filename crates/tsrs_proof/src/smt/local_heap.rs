//! Scalarize private finite heap columns. Addresses and the address-to-slot
//! tables from `lower::heap` remain ordinary values, so all aliases (including
//! cycles) still read and update the very same cells.
use super::{Arithmetic, BoolExpr, Expr, Function, NumExpr, Stmt, Type};
use crate::ir::{CmpOp, SourceSpan, StaticOperand};
use std::collections::BTreeMap;

struct Column {
    ty: Type,
    cells: Vec<String>,
}

#[derive(Default)]
struct Layout {
    columns: BTreeMap<String, Column>,
    names: usize,
}

// Keep validity tests shallow even for a column spanning all allocation sites.
fn any(tests: &[BoolExpr]) -> BoolExpr {
    match tests {
        [] => BoolExpr::False,
        [test] => test.clone(),
        _ => {
            let (a, b) = tests.split_at(tests.len() / 2);
            BoolExpr::or(any(a), any(b))
        }
    }
}

fn select(ty: Type, test: BoolExpr, yes: String, no: String) -> Expr {
    let cond = Box::new(test);
    if ty == Type::Boolean {
        Expr::Bool(BoolExpr::Ite {
            cond,
            then_value: Box::new(BoolExpr::Var(yes)),
            else_value: Box::new(BoolExpr::Var(no)),
        })
    } else {
        Expr::Num(NumExpr::Ite {
            cond,
            then_value: Box::new(NumExpr::Var(yes)),
            else_value: Box::new(NumExpr::Var(no)),
        })
    }
}

impl Layout {
    fn bind(&mut self, value: Expr, out: &mut Vec<Stmt>) -> Result<String, String> {
        self.names += 1;
        if self.names > 8192 {
            return Err("private heap expression budget exceeded".into());
        }
        let name = format!("#heap:{}", self.names);
        out.push(Stmt::Let { name: name.clone(), ty: None, value });
        Ok(name)
    }

    fn column(&self, name: &StaticOperand<String>) -> Result<&Column, String> {
        if name.awaits != 0 {
            return Err("suspension in a private heap access".into());
        }
        self.columns.get(&name.value).ok_or_else(|| "expected a private finite array".into())
    }

    fn cell(
        &self,
        name: &StaticOperand<String>,
        index: &StaticOperand<usize>,
    ) -> Result<String, String> {
        let column = self.column(name)?;
        if index.awaits != 0 || index.value >= column.cells.len() {
            return Err("invalid static heap index".into());
        }
        Ok(column.cells[index.value].clone())
    }

    // Enumerate actual integer slots. A range check alone would admit a
    // fractional property key. JS numeric equality intentionally accepts -0.
    fn address(
        &mut self,
        name: &StaticOperand<String>,
        mut index: NumExpr,
        span: SourceSpan,
        guard: &BoolExpr,
        out: &mut Vec<Stmt>,
    ) -> Result<Vec<BoolExpr>, String> {
        self.number(&mut index, guard, out)?;
        let addr = self.bind(Expr::Num(index), out)?;
        let tests = (0..self.column(name)?.cells.len())
            .map(|i| {
                BoolExpr::compare(CmpOp::Eq, NumExpr::Var(addr.clone()), NumExpr::Const(i as i128))
            })
            .collect::<Vec<_>>();
        let valid = any(&tests);
        out.push(Stmt::Assert(BoolExpr::implies(guard.clone(), valid), span));
        Ok(tests)
    }

    fn read(
        &mut self,
        name: &StaticOperand<String>,
        index: &NumExpr,
        span: SourceSpan,
        guard: &BoolExpr,
        out: &mut Vec<Stmt>,
    ) -> Result<String, String> {
        let tests = self.address(name, index.clone(), span, guard, out)?;
        let ty = self.column(name)?.ty;
        let mut result = self.column(name)?.cells[0].clone();
        for (i, test) in tests.into_iter().enumerate().skip(1) {
            let cell = self.column(name)?.cells[i].clone();
            result = self.bind(select(ty, test, cell, result), out)?;
        }
        Ok(result)
    }

    // Speculatively computed scalar terms are total. Only the validity
    // obligations for actually evaluated JS operands may be required.
    fn guards(
        &mut self,
        cond: &mut BoolExpr,
        guard: &BoolExpr,
        out: &mut Vec<Stmt>,
    ) -> Result<(BoolExpr, BoolExpr), String> {
        self.boolean(cond, guard, out)?;
        *cond = BoolExpr::Var(self.bind(Expr::Bool(cond.clone()), out)?);
        Ok((
            BoolExpr::and(guard.clone(), cond.clone()),
            BoolExpr::and(guard.clone(), BoolExpr::not(cond.clone())),
        ))
    }

    fn number(
        &mut self,
        n: &mut NumExpr,
        guard: &BoolExpr,
        out: &mut Vec<Stmt>,
    ) -> Result<(), String> {
        match n {
            NumExpr::Var(_) | NumExpr::Const(_) | NumExpr::Decimal(_) => {}
            NumExpr::Neg(value) => self.number(value, guard, out)?,
            NumExpr::Add(a, b)
            | NumExpr::Sub(a, b)
            | NumExpr::Mul(a, b)
            | NumExpr::Div { left: a, right: b, .. } => {
                self.number(a, guard, out)?;
                self.number(b, guard, out)?;
            }
            NumExpr::Ite { cond, then_value, else_value } => {
                let (yes, no) = self.guards(cond, guard, out)?;
                self.number(then_value, &yes, out)?;
                self.number(else_value, &no, out)?;
            }
            NumExpr::Length { name } => *n = NumExpr::Const(self.column(name)?.cells.len() as i128),
            NumExpr::Index { name, index } => *n = NumExpr::Var(self.cell(name, index)?),
            NumExpr::DynamicIndex { name, index, span } => {
                *n = NumExpr::Var(self.read(name, index, *span, guard, out)?);
            }
            _ => return Err("unsupported private heap number".into()),
        }
        Ok(())
    }

    fn boolean(
        &mut self,
        b: &mut BoolExpr,
        guard: &BoolExpr,
        out: &mut Vec<Stmt>,
    ) -> Result<(), String> {
        match b {
            BoolExpr::Var(_) | BoolExpr::True | BoolExpr::False => {}
            BoolExpr::Not(value) => self.boolean(value, guard, out)?,
            BoolExpr::And(a, b) | BoolExpr::Implies(a, b) => {
                let (yes, _) = self.guards(a, guard, out)?;
                self.boolean(b, &yes, out)?;
            }
            BoolExpr::Or(a, b) => {
                let (_, no) = self.guards(a, guard, out)?;
                self.boolean(b, &no, out)?;
            }
            BoolExpr::Iff(a, b) => {
                self.boolean(a, guard, out)?;
                self.boolean(b, guard, out)?;
            }
            BoolExpr::Compare(_, a, b) => {
                self.number(a, guard, out)?;
                self.number(b, guard, out)?;
            }
            BoolExpr::Call { args, .. } => {
                for arg in args {
                    self.value(arg, guard, out)?;
                }
            }
            BoolExpr::Ite { cond, then_value, else_value } => {
                let (yes, no) = self.guards(cond, guard, out)?;
                self.boolean(then_value, &yes, out)?;
                self.boolean(else_value, &no, out)?;
            }
            BoolExpr::ArrayIndex { name, index } => *b = BoolExpr::Var(self.cell(name, index)?),
            BoolExpr::DynamicIndex { name, index, span } => {
                *b = BoolExpr::Var(self.read(name, index, *span, guard, out)?);
            }
            _ => return Err("unsupported private heap predicate".into()),
        }
        Ok(())
    }

    fn value(
        &mut self,
        value: &mut Expr,
        guard: &BoolExpr,
        out: &mut Vec<Stmt>,
    ) -> Result<(), String> {
        match value {
            Expr::Var(name) if !self.columns.contains_key(name) => Ok(()),
            Expr::Num(n) => self.number(n, guard, out),
            Expr::Bool(b) => self.boolean(b, guard, out),
            _ => Err("expected a scalar private heap expression".into()),
        }
    }

    fn block(&mut self, body: Vec<Stmt>, top: bool) -> Result<Vec<Stmt>, String> {
        let mut out = vec![];
        for mut stmt in body {
            match &mut stmt {
                Stmt::Let { name, value, ty }
                    if top && matches!(value, Expr::Array(_) | Expr::BoolArray(_)) =>
                {
                    let (ty, items) = match (ty, value) {
                        (Some(Type::NumberArray) | None, Expr::Array(items)) => {
                            (Type::Number, items)
                        }
                        (Some(Type::BooleanArray) | None, Expr::BoolArray(items)) => {
                            (Type::Boolean, items)
                        }
                        _ => return Err("expected a typed private heap column".into()),
                    };
                    if items.is_empty() || items.len() > 256 || self.columns.contains_key(name) {
                        return Err("expected distinct nonempty finite heap columns".into());
                    }
                    let mut cells = vec![];
                    for mut item in std::mem::take(items) {
                        self.value(&mut item, &BoolExpr::True, &mut out)?;
                        cells.push(self.bind(item, &mut out)?);
                    }
                    self.columns.insert(name.clone(), Column { ty, cells });
                    continue;
                }
                Stmt::AssignIndex { name, index, value } => {
                    let cell = self.cell(name, index)?;
                    self.value(value, &BoolExpr::True, &mut out)?;
                    out.push(Stmt::Assign { name: cell, value: value.clone() });
                    continue;
                }
                Stmt::AssignDynamicIndex { name, index, value, span } => {
                    // Capture both operands before updating the first slot.
                    let tests =
                        self.address(name, *index.clone(), *span, &BoolExpr::True, &mut out)?;
                    self.value(value, &BoolExpr::True, &mut out)?;
                    let saved = self.bind(value.clone(), &mut out)?;
                    let column = self.column(name)?;
                    for (cell, test) in column.cells.iter().zip(tests) {
                        out.push(Stmt::Assign {
                            name: cell.clone(),
                            value: select(column.ty, test, saved.clone(), cell.clone()),
                        });
                    }
                    continue;
                }
                Stmt::Let { name, value, .. } | Stmt::Assign { name, value }
                    if !self.columns.contains_key(name) =>
                {
                    self.value(value, &BoolExpr::True, &mut out)?;
                }
                Stmt::Return(Some(value), _) => self.value(value, &BoolExpr::True, &mut out)?,
                Stmt::If { cond, then_branch, else_branch } => {
                    self.boolean(cond, &BoolExpr::True, &mut out)?;
                    *then_branch = self.block(std::mem::take(then_branch), false)?;
                    *else_branch = self.block(std::mem::take(else_branch), false)?;
                }
                Stmt::Block(inner) => *inner = self.block(std::mem::take(inner), false)?,
                Stmt::While { cond, first_var, body, .. } => {
                    // Evaluate a fresh guard prelude on every visit, including
                    // labeled continues and the skipped first do/while test.
                    let mut inner = vec![];
                    let mut test = std::mem::replace(cond, BoolExpr::True);
                    if let Some(flag) = first_var.take() {
                        test = BoolExpr::or(BoolExpr::Var(flag), test);
                    }
                    self.boolean(&mut test, &BoolExpr::True, &mut inner)?;
                    inner.push(Stmt::If {
                        cond: BoolExpr::not(test),
                        then_branch: vec![Stmt::Break],
                        else_branch: vec![],
                    });
                    inner.extend(self.block(std::mem::take(body), false)?);
                    *body = inner;
                }
                Stmt::Break | Stmt::Continue | Stmt::Jump { .. } => {}
                _ => return Err("unsupported private heap statement or dynamic allocation".into()),
            }
            out.push(stmt);
        }
        Ok(out)
    }
}

fn scalarize(f: &Function) -> Result<Function, String> {
    if f.arithmetic == Arithmetic::Collections || f.is_async {
        return Err("expected synchronous private heaps or scalar functions".into());
    }
    let mut copy = f.clone();
    if copy.heap {
        copy.body = Layout::default().block(copy.body, true)?;
        copy.heap = false;
    }
    Ok(copy)
}

pub(super) fn compare(a: &Function, b: &Function, arithmetic: Arithmetic) -> Result<(), String> {
    // Identical closed allocation programs simulate one another by pairing
    // the nth append to each column, at every iteration. This argument
    // depends on identical operations, never on a real-valued approximation
    // of two different JS computations. Check access obligations separately.
    if a.heap
        && b.heap
        && a.arithmetic == Arithmetic::Nonlinear
        && b.arithmetic == Arithmetic::Nonlinear
        && !a.trusted
        && !a.is_async
        && crate::vc::collect_calls(&a.body).is_empty()
        && crate::cache::semantic(a) == crate::cache::semantic(b)
    {
        let report = super::verify(a);
        if report.status == crate::vc::FunctionStatus::Verified && crate::quality::feasible(&report)
        {
            return Ok(());
        }
        return Err("unproved dynamic allocation or access obligations".into());
    }
    super::analysis::compare(&scalarize(a)?, &scalarize(b)?, arithmetic)
}
