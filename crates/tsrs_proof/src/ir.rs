//! A small, typed intermediate representation for the verified TypeScript
//! subset.

use std::collections::BTreeMap;

use serde::{Deserialize, Serialize};

use crate::kernel::{Formula, Lin, Rat};

/// A byte range in the source file with its one-based line and UTF-16 column.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct SourceSpan {
    pub start: u32,
    pub end: u32,
    pub line: u32,
    pub column: u32,
}

/// A type in the verified subset.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Type {
    Number,
    Boolean,
    Void,
    NumberArray,
    StringArray,
    BooleanArray,
    String,
    Record,
}

impl Type {
    pub fn is_number(self) -> bool {
        matches!(self, Type::Number)
    }

    pub fn is_boolean(self) -> bool {
        matches!(self, Type::Boolean)
    }
}

/// A syntactically fixed operand (a local name or literal index). Awaiting
/// it does not make the access dynamic, but the emitter must retain each await.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct StaticOperand<T> {
    pub value: T,
    pub awaits: usize,
}

/// A numeric expression.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum NumExpr {
    Await(Box<NumExpr>),
    Const(i128),
    Decimal(String),
    Var(String),
    Add(Box<NumExpr>, Box<NumExpr>),
    Sub(Box<NumExpr>, Box<NumExpr>),
    Mul(Box<NumExpr>, Box<NumExpr>),
    Div { left: Box<NumExpr>, right: Box<NumExpr>, span: SourceSpan },
    Neg(Box<NumExpr>),
    Call { name: String, args: Vec<Expr>, span: SourceSpan },
    Index { name: StaticOperand<String>, index: StaticOperand<usize> },
    DynamicIndex { name: StaticOperand<String>, index: Box<NumExpr>, span: SourceSpan },
    Length { name: StaticOperand<String> },
    StringLength(Box<StringExpr>),
    StringMethod { object: Box<StringExpr>, method: String, args: Vec<Expr> },
    Ite { cond: Box<BoolExpr>, then_value: Box<NumExpr>, else_value: Box<NumExpr> },
}

impl NumExpr {
    #[expect(clippy::should_implement_trait, reason = "IR constructor, not operator overloading")]
    pub fn add(left: NumExpr, right: NumExpr) -> NumExpr {
        NumExpr::Add(Box::new(left), Box::new(right))
    }

    #[expect(clippy::should_implement_trait, reason = "IR constructor, not operator overloading")]
    pub fn sub(left: NumExpr, right: NumExpr) -> NumExpr {
        NumExpr::Sub(Box::new(left), Box::new(right))
    }

    #[expect(clippy::should_implement_trait, reason = "IR constructor, not operator overloading")]
    pub fn mul(left: NumExpr, right: NumExpr) -> NumExpr {
        NumExpr::Mul(Box::new(left), Box::new(right))
    }

    #[expect(clippy::should_implement_trait, reason = "IR constructor, not operator overloading")]
    pub fn div(left: NumExpr, right: NumExpr) -> NumExpr {
        NumExpr::div_at(left, right, SourceSpan::default())
    }

    pub fn div_at(left: NumExpr, right: NumExpr, span: SourceSpan) -> NumExpr {
        NumExpr::Div { left: Box::new(left), right: Box::new(right), span }
    }

    #[expect(clippy::should_implement_trait, reason = "IR constructor, not operator overloading")]
    pub fn neg(value: NumExpr) -> NumExpr {
        NumExpr::Neg(Box::new(value))
    }

    #[must_use]
    pub fn subst(&self, values: &BTreeMap<String, NumExpr>) -> NumExpr {
        match self {
            NumExpr::Await(value) => NumExpr::Await(Box::new(value.subst(values))),
            NumExpr::Decimal(_) => self.clone(),
            NumExpr::Const(value) => NumExpr::Const(*value),
            NumExpr::Var(name) => values.get(name).cloned().unwrap_or_else(|| self.clone()),
            NumExpr::Add(left, right) => NumExpr::add(left.subst(values), right.subst(values)),
            NumExpr::Sub(left, right) => NumExpr::sub(left.subst(values), right.subst(values)),
            NumExpr::Mul(left, right) => NumExpr::mul(left.subst(values), right.subst(values)),
            NumExpr::Div { left, right, span } => {
                NumExpr::div_at(left.subst(values), right.subst(values), *span)
            }
            NumExpr::Neg(value) => NumExpr::neg(value.subst(values)),
            NumExpr::Call { name, args, span } => NumExpr::Call {
                name: name.clone(),
                args: args
                    .iter()
                    .map(|arg| match arg {
                        Expr::Num(value) => Expr::Num(value.subst(values)),
                        other => other.clone(),
                    })
                    .collect(),
                span: *span,
            },
            NumExpr::Index { name, index } => NumExpr::Index { name: name.clone(), index: *index },
            NumExpr::DynamicIndex { name, index, span } => NumExpr::DynamicIndex {
                name: name.clone(),
                index: Box::new(index.subst(values)),
                span: *span,
            },
            NumExpr::Length { name } => NumExpr::Length { name: name.clone() },
            NumExpr::StringLength(expression) => NumExpr::StringLength(expression.clone()),
            NumExpr::StringMethod { object, method, args } => NumExpr::StringMethod {
                object: object.clone(),
                method: method.clone(),
                args: args.clone(),
            },
            NumExpr::Ite { cond, then_value, else_value } => {
                let bools = BTreeMap::new();
                NumExpr::Ite {
                    cond: Box::new(cond.subst(values, &bools)),
                    then_value: Box::new(then_value.subst(values)),
                    else_value: Box::new(else_value.subst(values)),
                }
            }
        }
    }

    fn bind_strings(&self, bindings: &BTreeMap<String, StringExpr>) -> Self {
        match self {
            Self::StringLength(text) => {
                if let StringExpr::Var(name) = text.as_ref()
                    && let Some(bound) = bindings.get(name)
                {
                    return Self::StringLength(Box::new(bound.clone()));
                }
                self.clone()
            }
            Self::Add(a, b) => Self::add(a.bind_strings(bindings), b.bind_strings(bindings)),
            Self::Sub(a, b) => Self::sub(a.bind_strings(bindings), b.bind_strings(bindings)),
            Self::Mul(a, b) => Self::mul(a.bind_strings(bindings), b.bind_strings(bindings)),
            Self::Div { left, right, span } => {
                Self::div_at(left.bind_strings(bindings), right.bind_strings(bindings), *span)
            }
            Self::Neg(a) => Self::neg(a.bind_strings(bindings)),
            Self::Await(a) => a.bind_strings(bindings),
            _ => self.clone(),
        }
    }

    /// Convert to a linear expression, rejecting non-linear arithmetic.
    pub fn to_lin(&self) -> Result<Lin, String> {
        match self {
            NumExpr::Await(value) => value.to_lin(),
            NumExpr::Decimal(_) => {
                Err("decimal constants require @ieee754 or @nonlinear".to_owned())
            }
            NumExpr::Const(value) => Ok(Lin::constant(Rat::from_i128(*value))),
            NumExpr::Var(name) => Ok(Lin::var(name)),
            NumExpr::Add(left, right) => {
                let left = left.to_lin()?;
                let right = right.to_lin()?;
                left.add(&right).ok_or_else(|| "arithmetic overflow".to_owned())
            }
            NumExpr::Sub(left, right) => {
                let left = left.to_lin()?;
                let right = right.to_lin()?;
                left.sub(&right).ok_or_else(|| "arithmetic overflow".to_owned())
            }
            NumExpr::Mul(left, right) => {
                let left = left.to_lin()?;
                let right = right.to_lin()?;
                if let Some(constant) = left.constant_value() {
                    right.scale(constant).ok_or_else(|| "arithmetic overflow".to_owned())
                } else if let Some(constant) = right.constant_value() {
                    left.scale(constant).ok_or_else(|| "arithmetic overflow".to_owned())
                } else {
                    Err("non-linear multiplication is not supported".to_owned())
                }
            }
            NumExpr::Div { left, right, .. } => {
                let left = left.to_lin()?;
                let right = right.to_lin()?;
                let Some(constant) = right.constant_value() else {
                    return Err("division by a non-constant is not supported".to_owned());
                };
                if constant.is_zero() {
                    return Err("division by zero".to_owned());
                }
                let reciprocal = Rat::ONE
                    .checked_div(constant)
                    .ok_or_else(|| "arithmetic overflow".to_owned())?;
                left.scale(reciprocal).ok_or_else(|| "arithmetic overflow".to_owned())
            }
            NumExpr::Neg(value) => {
                let value = value.to_lin()?;
                value.neg().ok_or_else(|| "arithmetic overflow".to_owned())
            }
            NumExpr::Call { .. } => Err("calls are not allowed in contracts".to_owned()),
            NumExpr::Index { .. } | NumExpr::DynamicIndex { .. } | NumExpr::Length { .. } => {
                Err("array expression must be resolved before linear arithmetic".to_owned())
            }
            NumExpr::StringLength(value) => match value.as_ref() {
                StringExpr::Const(text) => {
                    Ok(Lin::constant(Rat::from_i128(crate::js_string::utf16_length(text) as i128)))
                }
                StringExpr::Var(name) => Ok(Lin::var(&format!("#length:{name}"))),
                _ => Err("expected a resolved string length".to_owned()),
            },
            NumExpr::StringMethod { .. } => {
                Err("string method calls must be resolved before linear arithmetic".to_owned())
            }
            NumExpr::Ite { .. } => {
                Err("conditional expression must be resolved before linear arithmetic".to_owned())
            }
        }
    }
}

/// A comparison operator.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum CmpOp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

/// A string expression.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum StringExpr {
    Await(Box<StringExpr>),
    Const(String),
    Var(String),
    Concat(Box<StringExpr>, Box<StringExpr>),
    Index { name: StaticOperand<String>, index: StaticOperand<usize> },
    ArrayIndex { array: Box<StringExpr>, index: StaticOperand<usize> },
    Method { object: Box<StringExpr>, method: String, args: Vec<Expr> },
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum BoolExpr {
    Await(Box<BoolExpr>),
    True,
    False,
    Var(String),
    Not(Box<BoolExpr>),
    And(Box<BoolExpr>, Box<BoolExpr>),
    Or(Box<BoolExpr>, Box<BoolExpr>),
    Implies(Box<BoolExpr>, Box<BoolExpr>),
    Iff(Box<BoolExpr>, Box<BoolExpr>),
    Compare(CmpOp, Box<NumExpr>, Box<NumExpr>),
    StringEq { left: StringExpr, right: StringExpr },
    StringMethod { object: Box<StringExpr>, method: String, args: Vec<Expr> },
    Call { name: String, args: Vec<Expr>, span: SourceSpan },
    ArrayIndex { name: StaticOperand<String>, index: StaticOperand<usize> },
    DynamicIndex { name: StaticOperand<String>, index: Box<NumExpr>, span: SourceSpan },
    Ite { cond: Box<BoolExpr>, then_value: Box<BoolExpr>, else_value: Box<BoolExpr> },
}

// Reduce polynomial comparisons before entering the linear proof kernel. Never
// introduce independent kernel variables for monomials or assume a product sign.
type Polynomial = BTreeMap<Vec<String>, i128>;

fn insert_term(poly: &mut Polynomial, term: Vec<String>, coefficient: i128) -> Option<()> {
    let sum = poly.get(&term).copied().unwrap_or_default().checked_add(coefficient)?;
    if sum == 0 {
        poly.remove(&term);
    } else {
        poly.insert(term, sum);
    }
    (poly.len() <= 256).then_some(())
}

fn polynomial(expr: &NumExpr, fuel: &mut usize) -> Option<Polynomial> {
    *fuel = fuel.checked_sub(1)?;
    match expr {
        NumExpr::Const(value) => Some(BTreeMap::from([(vec![], *value)])),
        NumExpr::Var(name) => Some(BTreeMap::from([(vec![name.clone()], 1)])),
        NumExpr::Await(value) => polynomial(value, fuel),
        NumExpr::Neg(value) => {
            let mut poly = polynomial(value, fuel)?;
            for coefficient in poly.values_mut() {
                *coefficient = coefficient.checked_neg()?;
            }
            Some(poly)
        }
        NumExpr::Add(a, b) | NumExpr::Sub(a, b) => {
            let mut poly = polynomial(a, fuel)?;
            for (term, coefficient) in polynomial(b, fuel)? {
                insert_term(
                    &mut poly,
                    term,
                    if matches!(expr, NumExpr::Sub(..)) {
                        coefficient.checked_neg()?
                    } else {
                        coefficient
                    },
                )?;
            }
            Some(poly)
        }
        NumExpr::Mul(a, b) => {
            let left = polynomial(a, fuel)?;
            let right = polynomial(b, fuel)?;
            let mut poly = BTreeMap::new();
            for (x, a) in left {
                for (y, b) in &right {
                    *fuel = fuel.checked_sub(1)?;
                    if x.len() + y.len() > 16 {
                        return None;
                    }
                    let mut term = x.clone();
                    term.extend_from_slice(y);
                    term.sort_unstable();
                    insert_term(&mut poly, term, a.checked_mul(*b)?)?;
                }
            }
            Some(poly)
        }
        _ => None,
    }
}

fn comparison_terms(op: CmpOp, left: &NumExpr, right: &NumExpr) -> Result<(Lin, Lin), String> {
    match (left.to_lin(), right.to_lin()) {
        (Ok(a), Ok(b)) => Ok((a, b)),
        (Err(error), _) | (_, Err(error)) => {
            let mut fuel = 4096;
            let mut poly = polynomial(left, &mut fuel).ok_or_else(|| error.clone())?;
            for (term, coefficient) in polynomial(right, &mut fuel).ok_or_else(|| error.clone())? {
                insert_term(
                    &mut poly,
                    term,
                    coefficient.checked_neg().ok_or("arithmetic overflow")?,
                )
                .ok_or("polynomial limit exceeded")?;
            }
            // A sum of nonnegative even monomials is always nonnegative.
            // Replace only universally true comparisons, including in assumptions.
            if matches!(op, CmpOp::Ge | CmpOp::Le)
                && poly.iter().all(|(term, c)| {
                    let sign = if op == CmpOp::Ge { *c >= 0 } else { *c <= 0 };
                    sign && term.len().is_multiple_of(2)
                        && term.as_chunks::<2>().0.iter().all(|pair| pair[0] == pair[1])
                })
            {
                return Ok((Lin::zero(), Lin::zero()));
            }
            let mut result = Lin::zero();
            for (term, coefficient) in poly {
                let c = Rat::from_i128(coefficient);
                let value = match term.as_slice() {
                    [] => Lin::constant(c),
                    [name] => Lin::var(name).scale(c).ok_or("arithmetic overflow")?,
                    _ => return Err(error),
                };
                result = result.add(&value).ok_or("arithmetic overflow")?;
            }
            Ok((result, Lin::zero()))
        }
    }
}

impl BoolExpr {
    #[expect(clippy::should_implement_trait, reason = "IR constructor, not operator overloading")]
    pub fn not(value: BoolExpr) -> BoolExpr {
        BoolExpr::Not(Box::new(value))
    }

    pub fn and(left: BoolExpr, right: BoolExpr) -> BoolExpr {
        BoolExpr::And(Box::new(left), Box::new(right))
    }

    pub fn or(left: BoolExpr, right: BoolExpr) -> BoolExpr {
        BoolExpr::Or(Box::new(left), Box::new(right))
    }

    pub fn implies(left: BoolExpr, right: BoolExpr) -> BoolExpr {
        BoolExpr::Implies(Box::new(left), Box::new(right))
    }

    pub fn iff(left: BoolExpr, right: BoolExpr) -> BoolExpr {
        match (&left, &right) {
            (BoolExpr::True, _) => right,
            (_, BoolExpr::True) => left,
            (BoolExpr::False, _) => BoolExpr::not(right),
            (_, BoolExpr::False) => BoolExpr::not(left),
            _ => BoolExpr::Iff(Box::new(left), Box::new(right)),
        }
    }

    pub fn compare(op: CmpOp, left: NumExpr, right: NumExpr) -> BoolExpr {
        BoolExpr::Compare(op, Box::new(left), Box::new(right))
    }

    #[must_use]
    pub fn subst(
        &self,
        nums: &BTreeMap<String, NumExpr>,
        bools: &BTreeMap<String, BoolExpr>,
    ) -> BoolExpr {
        match self {
            BoolExpr::Await(value) => BoolExpr::Await(Box::new(value.subst(nums, bools))),
            BoolExpr::True => BoolExpr::True,
            BoolExpr::False => BoolExpr::False,
            BoolExpr::Var(name) => bools.get(name).cloned().unwrap_or_else(|| self.clone()),
            BoolExpr::Not(value) => BoolExpr::not(value.subst(nums, bools)),
            BoolExpr::And(left, right) => {
                BoolExpr::and(left.subst(nums, bools), right.subst(nums, bools))
            }
            BoolExpr::Or(left, right) => {
                BoolExpr::or(left.subst(nums, bools), right.subst(nums, bools))
            }
            BoolExpr::Implies(left, right) => {
                BoolExpr::implies(left.subst(nums, bools), right.subst(nums, bools))
            }
            BoolExpr::Iff(left, right) => {
                BoolExpr::iff(left.subst(nums, bools), right.subst(nums, bools))
            }
            BoolExpr::Compare(op, left, right) => {
                BoolExpr::compare(*op, left.subst(nums), right.subst(nums))
            }
            BoolExpr::StringEq { left, right } => {
                BoolExpr::StringEq { left: left.clone(), right: right.clone() }
            }
            BoolExpr::StringMethod { object, method, args } => BoolExpr::StringMethod {
                object: object.clone(),
                method: method.clone(),
                args: args.clone(),
            },
            BoolExpr::Call { name, args, span } => BoolExpr::Call {
                name: name.clone(),
                args: args
                    .iter()
                    .map(|arg| match arg {
                        Expr::Num(value) => Expr::Num(value.subst(nums)),
                        Expr::Bool(value) => Expr::Bool(value.subst(nums, bools)),
                        other => other.clone(),
                    })
                    .collect(),
                span: *span,
            },
            BoolExpr::Ite { cond, then_value, else_value } => BoolExpr::Ite {
                cond: Box::new(cond.subst(nums, bools)),
                then_value: Box::new(then_value.subst(nums, bools)),
                else_value: Box::new(else_value.subst(nums, bools)),
            },
            BoolExpr::ArrayIndex { name, index } => {
                BoolExpr::ArrayIndex { name: name.clone(), index: *index }
            }
            BoolExpr::DynamicIndex { name, index, span } => BoolExpr::DynamicIndex {
                name: name.clone(),
                index: Box::new(index.subst(nums)),
                span: *span,
            },
        }
    }

    // String equalities become propositional atoms after capture-free binding.
    // Unknown relations stay unconstrained; equality of constants uses JS UTF-16.
    pub(crate) fn bind_strings(&self, bindings: &BTreeMap<String, StringExpr>) -> BoolExpr {
        let bind = |value: &StringExpr| match value {
            StringExpr::Var(name) => bindings.get(name).cloned().unwrap_or_else(|| value.clone()),
            _ => value.clone(),
        };
        match self {
            Self::Compare(op, a, b) => {
                Self::compare(*op, a.bind_strings(bindings), b.bind_strings(bindings))
            }
            Self::StringEq { left, right } => {
                Self::StringEq { left: bind(left), right: bind(right) }
            }
            Self::Not(a) => Self::not(a.bind_strings(bindings)),
            Self::And(a, b) => Self::and(a.bind_strings(bindings), b.bind_strings(bindings)),
            Self::Or(a, b) => Self::or(a.bind_strings(bindings), b.bind_strings(bindings)),
            Self::Iff(a, b) => Self::iff(a.bind_strings(bindings), b.bind_strings(bindings)),
            Self::Implies(a, b) => {
                Self::implies(a.bind_strings(bindings), b.bind_strings(bindings))
            }
            Self::Await(a) => a.bind_strings(bindings),
            _ => self.clone(),
        }
    }

    /// Convert to a kernel formula, normalising negated comparisons.
    pub fn to_formula(&self) -> Result<Formula, String> {
        match self {
            BoolExpr::Await(value) => value.to_formula(),
            BoolExpr::True => Ok(Formula::True),
            BoolExpr::False => Ok(Formula::False),
            BoolExpr::Var(name) => Ok(Formula::bool_var(name)),
            BoolExpr::Not(value) => match value.as_ref() {
                BoolExpr::Compare(op, left, right) => {
                    let inverted = match op {
                        CmpOp::Eq => CmpOp::Ne,
                        CmpOp::Ne => CmpOp::Eq,
                        CmpOp::Le => CmpOp::Gt,
                        CmpOp::Lt => CmpOp::Ge,
                        CmpOp::Ge => CmpOp::Lt,
                        CmpOp::Gt => CmpOp::Le,
                    };
                    BoolExpr::Compare(inverted, left.clone(), right.clone()).to_formula()
                }
                other => Ok(Formula::not(other.to_formula()?)),
            },
            BoolExpr::And(left, right) => Ok(Formula::and(left.to_formula()?, right.to_formula()?)),
            BoolExpr::Or(left, right) => Ok(Formula::or(left.to_formula()?, right.to_formula()?)),
            BoolExpr::Implies(left, right) => {
                Ok(Formula::implies(left.to_formula()?, right.to_formula()?))
            }
            BoolExpr::Iff(left, right) => Ok(Formula::iff(left.to_formula()?, right.to_formula()?)),
            BoolExpr::Compare(op, left, right) => {
                if let (NumExpr::Const(a), NumExpr::Const(b)) = (left.as_ref(), right.as_ref()) {
                    let value = match op {
                        CmpOp::Eq => a == b,
                        CmpOp::Ne => a != b,
                        CmpOp::Lt => a < b,
                        CmpOp::Le => a <= b,
                        CmpOp::Gt => a > b,
                        CmpOp::Ge => a >= b,
                    };
                    return Ok(if value { Formula::True } else { Formula::False });
                }
                let (left, right) = comparison_terms(*op, left, right)?;
                match op {
                    CmpOp::Eq => Ok(Formula::eq(left, right)),
                    CmpOp::Ne => Ok(Formula::or(
                        Formula::lt(left.clone(), right.clone()),
                        Formula::lt(right, left),
                    )),
                    CmpOp::Lt => Ok(Formula::lt(left, right)),
                    CmpOp::Le => Ok(Formula::le(left, right)),
                    CmpOp::Gt => Ok(Formula::lt(right, left)),
                    CmpOp::Ge => Ok(Formula::le(right, left)),
                }
            }
            BoolExpr::Call { .. } => Err("calls are not allowed in contracts".to_owned()),
            BoolExpr::StringEq { left, right } => {
                if let (StringExpr::Const(a), StringExpr::Const(b)) = (left, right) {
                    return Ok(if crate::js_string::strings_equal(a, b) {
                        Formula::True
                    } else {
                        Formula::False
                    });
                }
                if left == right {
                    return Ok(Formula::True);
                }
                let mut operands = [format!("{left:?}"), format!("{right:?}")];
                operands.sort();
                Ok(Formula::bool_var(&format!("#string-eq:{operands:?}")))
            }
            BoolExpr::StringMethod { .. } => {
                Err("string method calls must be resolved before formula conversion".to_owned())
            }
            BoolExpr::Ite { cond, then_value, else_value } => {
                let cond = cond.to_formula()?;
                Ok(Formula::or(
                    Formula::and(cond.clone(), then_value.to_formula()?),
                    Formula::and(Formula::not(cond), else_value.to_formula()?),
                ))
            }
            BoolExpr::ArrayIndex { .. } | BoolExpr::DynamicIndex { .. } => {
                Err("boolean array element must be resolved before formula conversion".to_owned())
            }
        }
    }
}

/// An expression in the verified subset.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Expr {
    Await(Box<Expr>),
    Var(String),
    Num(NumExpr),
    Bool(BoolExpr),
    Call { name: String, args: Vec<Expr>, span: SourceSpan },
    Array(Vec<Expr>),
    BoolArray(Vec<Expr>),
    StringArray(Vec<StringExpr>),
    String(String),
    StringConcat { left: StringExpr, right: StringExpr },
    StringSplit { object: Box<StringExpr>, separator: StringExpr, limit: Option<NumExpr> },
    StringArrayIndex { array: Box<Expr>, index: StaticOperand<usize> },
    Index { name: StaticOperand<String>, index: StaticOperand<usize> },
    StringValue(Box<StringExpr>),
    DynamicError(Box<StringExpr>),
    Error(String),
    Record(Vec<(String, Expr)>),
    Field { name: String, field: String },
}

impl Expr {
    #[must_use]
    pub fn subst(
        &self,
        nums: &BTreeMap<String, NumExpr>,
        bools: &BTreeMap<String, BoolExpr>,
    ) -> Expr {
        match self {
            Expr::Await(value) => Expr::Await(Box::new(value.subst(nums, bools))),
            Expr::Var(name) => {
                if let Some(value) = nums.get(name) {
                    Expr::Num(value.clone())
                } else if let Some(value) = bools.get(name) {
                    Expr::Bool(value.clone())
                } else {
                    Expr::Var(name.clone())
                }
            }
            Expr::Num(value) => Expr::Num(value.subst(nums)),
            Expr::Bool(value) => Expr::Bool(value.subst(nums, bools)),
            Expr::Call { name, args, span } => Expr::Call {
                name: name.clone(),
                args: args.iter().map(|arg| arg.subst(nums, bools)).collect(),
                span: *span,
            },
            Expr::Array(elements) => {
                Expr::Array(elements.iter().map(|element| element.subst(nums, bools)).collect())
            }
            Expr::BoolArray(elements) => {
                Expr::BoolArray(elements.iter().map(|element| element.subst(nums, bools)).collect())
            }
            Expr::StringArray(elements) => Expr::StringArray(elements.clone()),
            Expr::String(value) => Expr::String(value.clone()),
            Expr::StringConcat { left, right } => {
                Expr::StringConcat { left: left.clone(), right: right.clone() }
            }
            Expr::StringSplit { object, separator, limit } => Expr::StringSplit {
                object: object.clone(),
                separator: separator.clone(),
                limit: limit.clone(),
            },
            Expr::StringArrayIndex { array, index } => {
                Expr::StringArrayIndex { array: array.clone(), index: *index }
            }
            Expr::Index { name, index } => Expr::Index { name: name.clone(), index: *index },
            Expr::StringValue(expression) => Expr::StringValue(expression.clone()),
            Expr::DynamicError(expression) => Expr::DynamicError(expression.clone()),
            Expr::Error(message) => Expr::Error(message.clone()),
            Expr::Record(fields) => Expr::Record(
                fields
                    .iter()
                    .map(|(field, value)| (field.clone(), value.subst(nums, bools)))
                    .collect(),
            ),
            Expr::Field { name, field } => Expr::Field { name: name.clone(), field: field.clone() },
        }
    }
}

/// A statement in the verified subset.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Stmt {
    Let {
        name: String,
        ty: Option<Type>,
        value: Expr,
    },
    Assign {
        name: String,
        value: Expr,
    },
    AssignIndex {
        name: StaticOperand<String>,
        index: StaticOperand<usize>,
        value: Expr,
    },
    AssignDynamicIndex {
        name: StaticOperand<String>,
        index: Box<NumExpr>,
        value: Expr,
        span: SourceSpan,
    },
    ArrayCopy {
        source: StaticOperand<String>,
        destination: String,
        ty: Type,
    },
    ArrayPush {
        name: StaticOperand<String>,
        value: Expr,
        destination: Option<String>,
    },
    ArrayPop {
        name: StaticOperand<String>,
        destination: Option<String>,
        ty: Type,
    },
    If {
        cond: BoolExpr,
        then_branch: Vec<Stmt>,
        else_branch: Vec<Stmt>,
    },
    While {
        cond: BoolExpr,
        decreases: Option<Box<NumExpr>>,
        span: SourceSpan,
        invariant_spans: Vec<SourceSpan>,
        invariant_clauses: Vec<(BoolExpr, SourceSpan)>,
        decreases_span: Option<SourceSpan>,
        /// Set for a lowered `do` loop: the flag is true only on the first
        /// iteration, so verification checks that iteration from the actual
        /// entry state and the rest from an arbitrary loop head.
        first_var: Option<String>,
        body: Vec<Stmt>,
    },
    ForOfVar {
        is_await: bool,
        name: String,
        iterable: StaticOperand<String>,
        done: String,
        skip: String,
        body: Vec<Stmt>,
    },
    Return(Option<Expr>, SourceSpan),
    Throw(Expr),
    Try {
        try_block: Vec<Stmt>,
        catch_param: Option<String>,
        catch_block: Option<Vec<Stmt>>,
        finally_block: Vec<Stmt>,
    },
    Assert(BoolExpr, SourceSpan),
    Assume(BoolExpr, SourceSpan),
    Expr(Expr),
    Break,
    Continue,
    Jump {
        depth: usize,
        breaking: bool,
    },
    Block(Vec<Stmt>),
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum ScalarLiteral {
    Number(i128),
    Boolean(bool),
    String(String),
}

/// A function parameter.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Param {
    pub name: String,
    pub ty: Type,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub default: Option<ScalarLiteral>,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub enum Arithmetic {
    #[default]
    Kernel,
    Collections,
    Nonlinear,
    Ieee754,
}

/// A function in the verified subset.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Function {
    #[serde(default)]
    pub arithmetic: Arithmetic,
    /// Generated exclusively by the checked collection frontend. Never accept SMT from serialized IR.
    #[serde(skip)]
    pub(crate) collection_query: Option<Vec<String>>,
    #[serde(default)]
    pub heap: bool,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub finite: bool,
    pub name: String,
    pub exported: bool,
    pub default: bool,
    /// The return type and contracts describe the value after awaiting.
    pub is_async: bool,
    pub params: Vec<Param>,
    pub return_type: Type,
    pub requires: Vec<BoolExpr>,
    pub ensures: Vec<BoolExpr>,
    pub requires_spans: Vec<SourceSpan>,
    pub ensures_spans: Vec<SourceSpan>,
    pub decreases: Option<NumExpr>,
    #[serde(default)]
    pub decreases_span: Option<SourceSpan>,
    pub body: Vec<Stmt>,
    pub trusted: bool,
    pub verified: bool,
    pub total: bool,
    pub never_panics: bool,
    #[serde(default)]
    pub no_throw: bool,
    #[serde(default)]
    pub signals: Vec<(BoolExpr, SourceSpan)>,
    pub line: u32,
    pub span: SourceSpan,
    #[serde(default)]
    pub module_path: Option<String>,
    #[serde(default)]
    pub source_name: Option<String>,
    #[serde(default)]
    pub source_hash: Option<String>,
}

impl Function {
    pub fn param_type(&self, name: &str) -> Option<Type> {
        self.params.iter().find(|param| param.name == name).map(|param| param.ty)
    }
}

/// A parsed file in the verified subset.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Program {
    pub functions: Vec<Function>,
}
