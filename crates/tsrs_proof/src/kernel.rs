//! A small proof kernel for propositional logic and linear arithmetic.
//!
//! The kernel is intentionally tiny: it checks proof terms, and the tactic in
//! this module is untrusted.  A proof term is accepted only if [`check`]
//! returns the formula it proves.

use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use serde::{Deserialize, Serialize};

/// A rational number with a positive denominator.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct Rat {
    num: i128,
    den: i128,
}

impl<'de> Deserialize<'de> for Rat {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        #[derive(Deserialize)]
        struct RawRat {
            num: i128,
            den: i128,
        }

        let raw = RawRat::deserialize(deserializer)?;
        if raw.den <= 0 {
            return Err(serde::de::Error::custom("rational denominator must be positive"));
        }
        let rat = Rat::new(raw.num, raw.den)
            .ok_or_else(|| serde::de::Error::custom("invalid rational number"))?;
        if rat.num != raw.num || rat.den != raw.den {
            return Err(serde::de::Error::custom("rational number must be in canonical form"));
        }
        Ok(rat)
    }
}

impl Rat {
    pub const ZERO: Rat = Rat { num: 0, den: 1 };
    pub const ONE: Rat = Rat { num: 1, den: 1 };

    pub fn new(num: i128, den: i128) -> Option<Rat> {
        if den == 0 {
            return None;
        }
        let (num, den) =
            if den < 0 { (num.checked_neg()?, den.checked_neg()?) } else { (num, den) };
        if num == 0 {
            return Some(Rat::ZERO);
        }
        let g = gcd_u128(num.unsigned_abs(), den.unsigned_abs());
        let g = i128::try_from(g).ok()?;
        Some(Rat { num: num / g, den: den / g })
    }

    pub fn from_i128(num: i128) -> Rat {
        Rat { num, den: 1 }
    }

    pub fn is_zero(self) -> bool {
        self.num == 0
    }

    pub fn is_positive(self) -> bool {
        self.num > 0
    }

    pub fn is_negative(self) -> bool {
        self.num < 0
    }

    pub fn checked_add(self, other: Rat) -> Option<Rat> {
        let a = self.num.checked_mul(other.den)?;
        let b = other.num.checked_mul(self.den)?;
        let num = a.checked_add(b)?;
        let den = self.den.checked_mul(other.den)?;
        Rat::new(num, den)
    }

    pub fn checked_sub(self, other: Rat) -> Option<Rat> {
        self.checked_add(other.checked_neg()?)
    }

    pub fn checked_mul(self, other: Rat) -> Option<Rat> {
        let num = self.num.checked_mul(other.num)?;
        let den = self.den.checked_mul(other.den)?;
        Rat::new(num, den)
    }

    pub fn checked_div(self, other: Rat) -> Option<Rat> {
        if other.num == 0 {
            return None;
        }
        self.checked_mul(Rat::new(other.den, other.num)?)
    }

    pub fn checked_neg(self) -> Option<Rat> {
        Rat::new(self.num.checked_neg()?, self.den)
    }
}

impl Default for Rat {
    fn default() -> Rat {
        Rat::ZERO
    }
}

impl fmt::Display for Rat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.den == 1 {
            write!(f, "{}", self.num)
        } else {
            write!(f, "{}/{}", self.num, self.den)
        }
    }
}

impl fmt::Display for Lin {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut first = true;
        for (name, coeff) in &self.coeffs {
            if first {
                first = false;
            } else {
                write!(f, " + ")?;
            }
            write!(f, "{coeff}*{name}")?;
        }
        if !self.constant.is_zero() || first {
            if first { write!(f, "{}", self.constant) } else { write!(f, " + {}", self.constant) }
        } else {
            Ok(())
        }
    }
}

impl fmt::Display for Atom {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Atom::Eq(a, b) => write!(f, "{a} = {b}"),
            Atom::Le(a, b) => write!(f, "{a} <= {b}"),
            Atom::Lt(a, b) => write!(f, "{a} < {b}"),
            Atom::BoolVar(name) => write!(f, "{name}"),
        }
    }
}

impl fmt::Display for Formula {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Formula::True => write!(f, "true"),
            Formula::False => write!(f, "false"),
            Formula::Atom(atom) => write!(f, "{atom}"),
            Formula::And(a, b) => write!(f, "({a} && {b})"),
            Formula::Or(a, b) => write!(f, "({a} || {b})"),
            Formula::Not(a) => write!(f, "!{a}"),
            Formula::Implies(a, b) => write!(f, "({a} => {b})"),
        }
    }
}

fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

/// A linear expression: a sum of variables with rational coefficients plus a
/// constant.
#[derive(Clone, Debug, PartialEq, Eq, Default, Serialize, Deserialize)]
pub struct Lin {
    pub coeffs: BTreeMap<String, Rat>,
    pub constant: Rat,
}

impl Lin {
    pub fn zero() -> Lin {
        Lin { coeffs: BTreeMap::new(), constant: Rat::ZERO }
    }

    pub fn constant(c: Rat) -> Lin {
        Lin { coeffs: BTreeMap::new(), constant: c }
    }

    pub fn var(name: &str) -> Lin {
        let mut coeffs = BTreeMap::new();
        coeffs.insert(name.to_owned(), Rat::ONE);
        Lin { coeffs, constant: Rat::ZERO }
    }

    pub fn is_constant(&self) -> bool {
        self.coeffs.is_empty()
    }

    pub fn constant_value(&self) -> Option<Rat> {
        self.is_constant().then_some(self.constant)
    }

    pub fn coeff(&self, name: &str) -> Rat {
        self.coeffs.get(name).copied().unwrap_or(Rat::ZERO)
    }

    pub fn add(&self, other: &Lin) -> Option<Lin> {
        let mut coeffs = self.coeffs.clone();
        for (name, coeff) in &other.coeffs {
            let sum = coeffs.get(name).copied().unwrap_or(Rat::ZERO).checked_add(*coeff)?;
            if sum.is_zero() {
                coeffs.remove(name);
            } else {
                coeffs.insert(name.clone(), sum);
            }
        }
        let constant = self.constant.checked_add(other.constant)?;
        Some(Lin { coeffs, constant })
    }

    pub fn sub(&self, other: &Lin) -> Option<Lin> {
        self.add(&other.neg()?)
    }

    pub fn scale(&self, factor: Rat) -> Option<Lin> {
        if factor.is_zero() {
            return Some(Lin::zero());
        }
        let mut coeffs = BTreeMap::new();
        for (name, coeff) in &self.coeffs {
            let scaled = coeff.checked_mul(factor)?;
            if !scaled.is_zero() {
                coeffs.insert(name.clone(), scaled);
            }
        }
        let constant = self.constant.checked_mul(factor)?;
        Some(Lin { coeffs, constant })
    }

    pub fn neg(&self) -> Option<Lin> {
        self.scale(Rat::from_i128(-1))
    }
}

/// An atomic proposition.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Atom {
    Eq(Lin, Lin),
    Le(Lin, Lin),
    Lt(Lin, Lin),
    BoolVar(String),
}

/// A propositional formula with linear arithmetic atoms.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Formula {
    True,
    False,
    Atom(Atom),
    And(Box<Formula>, Box<Formula>),
    Or(Box<Formula>, Box<Formula>),
    Not(Box<Formula>),
    Implies(Box<Formula>, Box<Formula>),
}

impl Formula {
    pub fn atom(atom: Atom) -> Formula {
        Formula::Atom(atom)
    }

    pub fn eq(a: Lin, b: Lin) -> Formula {
        Formula::Atom(Atom::Eq(a, b))
    }

    pub fn le(a: Lin, b: Lin) -> Formula {
        Formula::Atom(Atom::Le(a, b))
    }

    pub fn lt(a: Lin, b: Lin) -> Formula {
        Formula::Atom(Atom::Lt(a, b))
    }

    pub fn bool_var(name: &str) -> Formula {
        Formula::Atom(Atom::BoolVar(name.to_owned()))
    }

    pub fn and(a: Formula, b: Formula) -> Formula {
        if a == b {
            return a;
        }
        match (a, b) {
            (Formula::False, _) | (_, Formula::False) => Formula::False,
            (Formula::True, other) | (other, Formula::True) => other,
            (a, b) => Formula::And(Box::new(a), Box::new(b)),
        }
    }

    pub fn or(a: Formula, b: Formula) -> Formula {
        if a == b {
            return a;
        }
        match (a, b) {
            (Formula::True, _) | (_, Formula::True) => Formula::True,
            (Formula::False, other) | (other, Formula::False) => other,
            (a, b) => Formula::Or(Box::new(a), Box::new(b)),
        }
    }

    #[expect(
        clippy::should_implement_trait,
        reason = "formula constructor, not operator overloading"
    )]
    pub fn not(a: Formula) -> Formula {
        match a {
            Formula::True => Formula::False,
            Formula::False => Formula::True,
            Formula::Not(inner) => *inner,
            other => Formula::Not(Box::new(other)),
        }
    }

    pub fn implies(a: Formula, b: Formula) -> Formula {
        match (a, b) {
            (Formula::False, _) | (_, Formula::True) => Formula::True,
            (Formula::True, other) => other,
            (a, Formula::False) => Formula::not(a),
            (a, b) => Formula::Implies(Box::new(a), Box::new(b)),
        }
    }

    pub fn iff(a: Formula, b: Formula) -> Formula {
        Formula::and(Formula::implies(a.clone(), b.clone()), Formula::implies(b, a))
    }
}

/// A linear inequality used by the arithmetic solver.
#[derive(Clone, Debug)]
struct WorkingIneq {
    lin: Lin,
    strict: bool,
    cert: Vec<Rat>,
}

/// A Farkas certificate: non-negative coefficients over the flattened
/// hypotheses (and, for a goal, the negated goal).
pub type Certificate = Vec<(usize, Rat)>;

/// A proof term.  The kernel checks each constructor.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum Proof {
    Assume(Formula),
    TrueIntro,
    AndIntro(Box<Proof>, Box<Proof>),
    AndElimL(Box<Proof>),
    AndElimR(Box<Proof>),
    OrIntroL(Box<Proof>, Formula),
    OrIntroR(Formula, Box<Proof>),
    OrElim(Box<Proof>, Box<Proof>, Box<Proof>),
    ImpliesIntro(Formula, Box<Proof>),
    ImpliesElim(Box<Proof>, Box<Proof>),
    NotIntro(Formula, Box<Proof>),
    NotElim(Box<Proof>, Box<Proof>),
    FalseElim(Box<Proof>, Formula),
    Refl(Lin),
    Sym(Box<Proof>),
    Trans(Box<Proof>, Box<Proof>),
    EqFromLe(Box<Proof>, Box<Proof>),
    Omega { goal: Formula, cert: Certificate },
    Cases { cond: Formula, when_true: Box<Proof>, when_false: Box<Proof> },
    Cut { formula: Formula, proof_of_formula: Box<Proof>, proof_of_goal: Box<Proof> },
}

/// Destroy a formula without recursive `Drop` calls. Callers constructing
/// very deep values outside the bounded kernel API should use this helper.
pub fn drop_formula_iteratively(formula: Formula) {
    let mut stack = vec![formula];
    while let Some(current) = stack.pop() {
        match current {
            Formula::And(left, right)
            | Formula::Or(left, right)
            | Formula::Implies(left, right) => {
                stack.push(*left);
                stack.push(*right);
            }
            Formula::Not(inner) => stack.push(*inner),
            Formula::True | Formula::False | Formula::Atom(_) => {}
        }
    }
}

/// Destroy a proof term, including every formula it embeds, without recursive
/// `Drop` calls. Use this for proofs constructed outside the bounded checker.
pub fn drop_proof_iteratively(proof: Proof) {
    let mut proofs = vec![proof];
    let mut formulas = Vec::new();
    loop {
        while let Some(current) = proofs.pop() {
            match current {
                Proof::TrueIntro | Proof::Refl(_) => {}
                Proof::Assume(formula) => formulas.push(formula),
                Proof::AndIntro(left, right)
                | Proof::ImpliesElim(left, right)
                | Proof::NotElim(left, right)
                | Proof::Trans(left, right)
                | Proof::EqFromLe(left, right) => {
                    proofs.push(*left);
                    proofs.push(*right);
                }
                Proof::AndElimL(inner) | Proof::AndElimR(inner) | Proof::Sym(inner) => {
                    proofs.push(*inner);
                }
                Proof::OrIntroL(inner, formula)
                | Proof::NotIntro(formula, inner)
                | Proof::OrIntroR(formula, inner)
                | Proof::ImpliesIntro(formula, inner)
                | Proof::FalseElim(inner, formula) => {
                    proofs.push(*inner);
                    formulas.push(formula);
                }
                Proof::OrElim(case_left, case_right, branch) => {
                    proofs.push(*case_left);
                    proofs.push(*case_right);
                    proofs.push(*branch);
                }
                Proof::Omega { goal, cert } => {
                    formulas.push(goal);
                    drop(cert);
                }
                Proof::Cases { cond, when_true, when_false } => {
                    formulas.push(cond);
                    proofs.push(*when_true);
                    proofs.push(*when_false);
                }
                Proof::Cut { formula, proof_of_formula, proof_of_goal } => {
                    formulas.push(formula);
                    proofs.push(*proof_of_formula);
                    proofs.push(*proof_of_goal);
                }
            }
        }
        let Some(formula) = formulas.pop() else {
            break;
        };
        match formula {
            Formula::And(left, right)
            | Formula::Or(left, right)
            | Formula::Implies(left, right) => {
                formulas.push(*left);
                formulas.push(*right);
            }
            Formula::Not(inner) => formulas.push(*inner),
            Formula::True | Formula::False | Formula::Atom(_) => {}
        }
    }
}

/// Why a proof term was rejected.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum KernelError {
    AssumptionNotFound(Formula),
    ExpectedAnd(Formula),
    ExpectedOr(Formula),
    ExpectedImplies(Formula),
    ExpectedNot(Formula),
    ExpectedEq(Formula),
    ExpectedLe(Formula),
    ExpectedFalse(Formula),
    GoalMismatch { expected: Formula, found: Formula },
    OmegaGoal(Formula),
    OmegaIndex(usize),
    OmegaNegativeCoefficient,
    OmegaNotContradiction,
    Overflow,
    NoProof(Formula),
    ProofTooDeep,
    ProofTooLarge,
    FormulaTooDeep,
    FormulaTooLarge,
}

impl fmt::Display for KernelError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            KernelError::AssumptionNotFound(formula) => {
                write!(f, "assumption not found: {formula:?}")
            }
            KernelError::ExpectedAnd(formula) => {
                write!(f, "expected a conjunction, got {formula:?}")
            }
            KernelError::ExpectedOr(formula) => {
                write!(f, "expected a disjunction, got {formula:?}")
            }
            KernelError::ExpectedImplies(formula) => {
                write!(f, "expected an implication, got {formula:?}")
            }
            KernelError::ExpectedNot(formula) => write!(f, "expected a negation, got {formula:?}"),
            KernelError::ExpectedEq(formula) => write!(f, "expected an equality, got {formula:?}"),
            KernelError::ExpectedLe(formula) => {
                write!(f, "expected a non-strict inequality, got {formula:?}")
            }
            KernelError::ExpectedFalse(formula) => write!(f, "expected false, got {formula:?}"),
            KernelError::GoalMismatch { expected, found } => {
                write!(f, "goal mismatch: expected {expected:?}, found {found:?}")
            }
            KernelError::OmegaGoal(formula) => {
                write!(f, "omega cannot prove this goal: {formula:?}")
            }
            KernelError::OmegaIndex(index) => {
                write!(f, "omega certificate index out of range: {index}")
            }
            KernelError::OmegaNegativeCoefficient => {
                write!(f, "omega certificate has a negative coefficient")
            }
            KernelError::OmegaNotContradiction => {
                write!(f, "omega certificate does not derive a contradiction")
            }
            KernelError::Overflow => write!(f, "arithmetic overflow while checking a proof"),
            KernelError::NoProof(formula) => write!(f, "no proof found for {formula:?}"),
            KernelError::ProofTooDeep => write!(f, "proof term exceeds the nesting limit"),
            KernelError::ProofTooLarge => write!(f, "proof term exceeds the node limit"),
            KernelError::FormulaTooDeep => write!(f, "formula exceeds the nesting limit"),
            KernelError::FormulaTooLarge => write!(f, "formula exceeds the node limit"),
        }
    }
}

/// Check a proof term against a context and return the formula it proves.
const MAX_PROOF_DEPTH: usize = 32;
const MAX_PROOF_NODES: usize = 16_384;
const MAX_FORMULA_DEPTH: usize = 64;
const MAX_FORMULA_NODES: usize = 4096;
const MAX_OMEGA_CERT_ENTRIES: usize = 4096;

thread_local! {
    static PROOF_CHECK_DEPTH: Cell<usize> = const { Cell::new(0) };
}

struct ProofDepthGuard;

impl Drop for ProofDepthGuard {
    fn drop(&mut self) {
        PROOF_CHECK_DEPTH.with(|depth| depth.set(depth.get().saturating_sub(1)));
    }
}

#[expect(
    clippy::result_large_err,
    reason = "the kernel error carries the rejected formula for diagnostics"
)]
pub fn check(ctx: &[Formula], proof: &Proof) -> Result<Formula, KernelError> {
    PROOF_CHECK_DEPTH.with(|depth| {
        let current = depth.get();
        if current >= MAX_PROOF_DEPTH {
            return Err(KernelError::ProofTooDeep);
        }
        if current == 0 {
            validate_work_limits(ctx, proof)?;
        }
        depth.set(current + 1);
        let _guard = ProofDepthGuard;
        check_body(ctx, proof)
    })
}

/// Validate a formula against the kernel's direct-API work limits without
/// recursively walking it on the call stack.
#[expect(
    clippy::result_large_err,
    reason = "the kernel error carries the rejected formula for diagnostics"
)]
pub fn validate_formula(formula: &Formula) -> Result<(), KernelError> {
    let mut stack = vec![(formula, 1usize)];
    let mut nodes = 0usize;
    while let Some((formula, depth)) = stack.pop() {
        if depth > MAX_FORMULA_DEPTH {
            return Err(KernelError::FormulaTooDeep);
        }
        nodes = nodes.saturating_add(1);
        match formula {
            Formula::True | Formula::False | Formula::Atom(Atom::BoolVar(_)) => {}
            Formula::Atom(
                Atom::Eq(left, right) | Atom::Le(left, right) | Atom::Lt(left, right),
            ) => {
                nodes = nodes.saturating_add(left.coeffs.len()).saturating_add(right.coeffs.len());
            }
            Formula::And(left, right)
            | Formula::Or(left, right)
            | Formula::Implies(left, right) => {
                stack.push((left, depth + 1));
                stack.push((right, depth + 1));
            }
            Formula::Not(inner) => stack.push((inner, depth + 1)),
        }
        if nodes > MAX_FORMULA_NODES {
            return Err(KernelError::FormulaTooLarge);
        }
    }
    Ok(())
}

#[expect(
    clippy::result_large_err,
    reason = "the kernel error carries the rejected formula for diagnostics"
)]
fn validate_work_limits(ctx: &[Formula], proof: &Proof) -> Result<(), KernelError> {
    for formula in ctx {
        validate_formula(formula)?;
    }
    let mut stack = vec![proof];
    let mut nodes = 0usize;
    while let Some(proof) = stack.pop() {
        nodes += 1;
        if nodes > MAX_PROOF_NODES {
            return Err(KernelError::ProofTooLarge);
        }
        match proof {
            Proof::Assume(formula) => validate_formula(formula)?,
            Proof::TrueIntro => {}
            Proof::AndIntro(left, right)
            | Proof::ImpliesElim(left, right)
            | Proof::NotElim(left, right)
            | Proof::Trans(left, right)
            | Proof::EqFromLe(left, right) => {
                stack.push(left);
                stack.push(right);
            }
            Proof::AndElimL(inner) | Proof::AndElimR(inner) | Proof::Sym(inner) => {
                stack.push(inner);
            }
            Proof::OrElim(left, middle, right) => {
                stack.push(left);
                stack.push(middle);
                stack.push(right);
            }
            Proof::OrIntroL(inner, formula)
            | Proof::OrIntroR(formula, inner)
            | Proof::ImpliesIntro(formula, inner)
            | Proof::NotIntro(formula, inner)
            | Proof::FalseElim(inner, formula) => {
                validate_formula(formula)?;
                stack.push(inner);
            }
            Proof::Refl(lin) => {
                nodes = nodes.saturating_add(lin.coeffs.len());
                if nodes > MAX_PROOF_NODES {
                    return Err(KernelError::ProofTooLarge);
                }
            }
            Proof::Omega { goal, cert } => {
                validate_formula(goal)?;
                if cert.len() > MAX_OMEGA_CERT_ENTRIES {
                    return Err(KernelError::ProofTooLarge);
                }
            }
            Proof::Cases { cond, when_true, when_false } => {
                validate_formula(cond)?;
                stack.push(when_true);
                stack.push(when_false);
            }
            Proof::Cut { formula, proof_of_formula, proof_of_goal } => {
                validate_formula(formula)?;
                stack.push(proof_of_formula);
                stack.push(proof_of_goal);
            }
        }
    }
    Ok(())
}

#[expect(
    clippy::result_large_err,
    reason = "the kernel error carries the rejected formula for diagnostics"
)]
fn check_body(ctx: &[Formula], proof: &Proof) -> Result<Formula, KernelError> {
    match proof {
        Proof::Assume(formula) => {
            if ctx.iter().any(|f| f == formula) {
                Ok(formula.clone())
            } else {
                Err(KernelError::AssumptionNotFound(formula.clone()))
            }
        }
        Proof::TrueIntro => Ok(Formula::True),
        Proof::AndIntro(left, right) => {
            let a = check(ctx, left)?;
            let b = check(ctx, right)?;
            Ok(Formula::And(Box::new(a), Box::new(b)))
        }
        Proof::AndElimL(proof) => match check(ctx, proof)? {
            Formula::And(a, _) => Ok(*a),
            other => Err(KernelError::ExpectedAnd(other)),
        },
        Proof::AndElimR(proof) => match check(ctx, proof)? {
            Formula::And(_, b) => Ok(*b),
            other => Err(KernelError::ExpectedAnd(other)),
        },
        Proof::OrIntroL(proof, right) => {
            let left = check(ctx, proof)?;
            Ok(Formula::Or(Box::new(left), Box::new(right.clone())))
        }
        Proof::OrIntroR(left, proof) => {
            let right = check(ctx, proof)?;
            Ok(Formula::Or(Box::new(left.clone()), Box::new(right)))
        }
        Proof::OrElim(disjunction, when_left, when_right) => {
            let disjunction_formula = check(ctx, disjunction)?;
            let Formula::Or(a, b) = disjunction_formula.clone() else {
                return Err(KernelError::ExpectedOr(disjunction_formula));
            };
            let left_formula = check(ctx, when_left)?;
            let Formula::Implies(left_a, left_goal) = left_formula.clone() else {
                return Err(KernelError::ExpectedImplies(left_formula));
            };
            if left_a != a {
                return Err(KernelError::GoalMismatch { expected: *a, found: *left_a });
            }
            let right_formula = check(ctx, when_right)?;
            let Formula::Implies(right_b, right_goal) = right_formula.clone() else {
                return Err(KernelError::ExpectedImplies(right_formula));
            };
            if right_b != b {
                return Err(KernelError::GoalMismatch { expected: *b, found: *right_b });
            }
            if left_goal == right_goal {
                Ok(*left_goal)
            } else {
                Err(KernelError::GoalMismatch { expected: *left_goal, found: *right_goal })
            }
        }
        Proof::ImpliesIntro(assumption, proof) => {
            let mut inner_ctx = ctx.to_vec();
            inner_ctx.push(assumption.clone());
            let conclusion = check(&inner_ctx, proof)?;
            Ok(Formula::Implies(Box::new(assumption.clone()), Box::new(conclusion)))
        }
        Proof::ImpliesElim(implication, argument) => {
            let implication_formula = check(ctx, implication)?;
            let Formula::Implies(a, b) = implication_formula.clone() else {
                return Err(KernelError::ExpectedImplies(implication_formula));
            };
            let proved = check(ctx, argument)?;
            if proved == *a {
                Ok(*b)
            } else {
                Err(KernelError::GoalMismatch { expected: *a, found: proved })
            }
        }
        Proof::NotIntro(assumption, proof) => {
            let mut inner_ctx = ctx.to_vec();
            inner_ctx.push(assumption.clone());
            let conclusion = check(&inner_ctx, proof)?;
            if conclusion == Formula::False {
                Ok(Formula::Not(Box::new(assumption.clone())))
            } else {
                Err(KernelError::ExpectedFalse(conclusion))
            }
        }
        Proof::NotElim(negation, argument) => {
            let negation_formula = check(ctx, negation)?;
            let Formula::Not(a) = negation_formula.clone() else {
                return Err(KernelError::ExpectedNot(negation_formula));
            };
            let proved = check(ctx, argument)?;
            if proved == *a {
                Ok(Formula::False)
            } else {
                Err(KernelError::GoalMismatch { expected: *a, found: proved })
            }
        }
        Proof::FalseElim(proof, formula) => {
            let conclusion = check(ctx, proof)?;
            if conclusion == Formula::False {
                Ok(formula.clone())
            } else {
                Err(KernelError::ExpectedFalse(conclusion))
            }
        }
        Proof::Refl(term) => Ok(Formula::eq(term.clone(), term.clone())),
        Proof::Sym(proof) => match check(ctx, proof)? {
            Formula::Atom(Atom::Eq(a, b)) => Ok(Formula::eq(b, a)),
            other => Err(KernelError::ExpectedEq(other)),
        },
        Proof::Trans(left, right) => {
            let left_formula = check(ctx, left)?;
            let Formula::Atom(Atom::Eq(a, b)) = left_formula.clone() else {
                return Err(KernelError::ExpectedEq(left_formula));
            };
            let right_formula = check(ctx, right)?;
            let Formula::Atom(Atom::Eq(c, d)) = right_formula.clone() else {
                return Err(KernelError::ExpectedEq(right_formula));
            };
            if b == c {
                Ok(Formula::eq(a, d))
            } else {
                Err(KernelError::GoalMismatch {
                    expected: Formula::eq(b, c.clone()),
                    found: Formula::eq(c, d),
                })
            }
        }
        Proof::EqFromLe(left, right) => {
            let left_formula = check(ctx, left)?;
            let Formula::Atom(Atom::Le(a, b)) = left_formula.clone() else {
                return Err(KernelError::ExpectedLe(left_formula));
            };
            let right_formula = check(ctx, right)?;
            let Formula::Atom(Atom::Le(c, d)) = right_formula.clone() else {
                return Err(KernelError::ExpectedLe(right_formula));
            };
            if a == d && b == c {
                Ok(Formula::eq(a, b))
            } else {
                Err(KernelError::GoalMismatch {
                    expected: Formula::le(a, b),
                    found: Formula::le(c, d),
                })
            }
        }
        Proof::Omega { goal, cert } => {
            check_omega(ctx, goal, cert)?;
            Ok(goal.clone())
        }
        Proof::Cases { cond, when_true, when_false } => {
            let true_formula = check(ctx, when_true)?;
            let Formula::Implies(true_cond, true_goal) = true_formula.clone() else {
                return Err(KernelError::ExpectedImplies(true_formula));
            };
            let false_formula = check(ctx, when_false)?;
            let Formula::Implies(false_cond, false_goal) = false_formula.clone() else {
                return Err(KernelError::ExpectedImplies(false_formula));
            };
            if *true_cond != *cond || *false_cond != Formula::not(cond.clone()) {
                return Err(KernelError::GoalMismatch {
                    expected: Formula::implies(cond.clone(), *true_goal),
                    found: Formula::implies(*false_cond, *false_goal),
                });
            }
            if true_goal == false_goal {
                Ok(*true_goal)
            } else {
                Err(KernelError::GoalMismatch { expected: *true_goal, found: *false_goal })
            }
        }
        Proof::Cut { formula, proof_of_formula, proof_of_goal } => {
            let proved = check(ctx, proof_of_formula)?;
            if proved != *formula {
                return Err(KernelError::GoalMismatch { expected: formula.clone(), found: proved });
            }
            let mut inner_ctx = ctx.to_vec();
            inner_ctx.push(formula.clone());
            check(&inner_ctx, proof_of_goal)
        }
    }
}

fn flatten_context(ctx: &[Formula]) -> Option<Vec<(Lin, bool)>> {
    let mut out = Vec::new();
    for formula in ctx {
        flatten_formula(formula, &mut out)?;
    }
    Some(out)
}

fn flatten_formula(formula: &Formula, out: &mut Vec<(Lin, bool)>) -> Option<()> {
    match formula {
        Formula::Atom(Atom::Le(a, b)) => out.push((a.sub(b)?, false)),
        Formula::Atom(Atom::Lt(a, b)) => out.push((a.sub(b)?, true)),
        Formula::Atom(Atom::Eq(a, b)) => {
            out.push((a.sub(b)?, false));
            out.push((b.sub(a)?, false));
        }
        Formula::Atom(Atom::BoolVar(_))
        | Formula::True
        | Formula::False
        | Formula::Or(_, _)
        | Formula::Implies(_, _) => {}
        Formula::And(a, b) => {
            flatten_formula(a, out)?;
            flatten_formula(b, out)?;
        }
        Formula::Not(inner) => match inner.as_ref() {
            Formula::Atom(Atom::Le(a, b)) => out.push((b.sub(a)?, true)),
            Formula::Atom(Atom::Lt(a, b)) => out.push((b.sub(a)?, false)),
            _ => {}
        },
    }
    Some(())
}

#[expect(
    clippy::result_large_err,
    reason = "the kernel error carries the rejected formula for diagnostics"
)]
fn check_omega(ctx: &[Formula], goal: &Formula, cert: &Certificate) -> Result<(), KernelError> {
    let mut ineqs = flatten_context(ctx).ok_or(KernelError::Overflow)?;
    match goal {
        Formula::Atom(Atom::Le(a, b)) => {
            ineqs.push((b.sub(a).ok_or(KernelError::Overflow)?, true));
        }
        Formula::Atom(Atom::Lt(a, b)) => {
            ineqs.push((b.sub(a).ok_or(KernelError::Overflow)?, false));
        }
        Formula::False => {}
        _ => return Err(KernelError::OmegaGoal(goal.clone())),
    }
    let mut sum = Lin::zero();
    let mut strict = false;
    for (index, coeff) in cert {
        let (lin, is_strict) = ineqs.get(*index).ok_or(KernelError::OmegaIndex(*index))?;
        if coeff.is_negative() {
            return Err(KernelError::OmegaNegativeCoefficient);
        }
        if coeff.is_zero() {
            continue;
        }
        let scaled = lin.scale(*coeff).ok_or(KernelError::Overflow)?;
        sum = sum.add(&scaled).ok_or(KernelError::Overflow)?;
        if *is_strict {
            strict = true;
        }
    }
    let Some(constant) = sum.constant_value() else {
        return Err(KernelError::OmegaNotContradiction);
    };
    if constant.is_positive() || (constant.is_zero() && strict) {
        Ok(())
    } else {
        Err(KernelError::OmegaNotContradiction)
    }
}

fn is_contradiction(ineq: &WorkingIneq) -> bool {
    let Some(constant) = ineq.lin.constant_value() else {
        return false;
    };
    constant.is_positive() || (constant.is_zero() && ineq.strict)
}

fn certificate_from_coeffs(coeffs: &[Rat]) -> Certificate {
    coeffs
        .iter()
        .enumerate()
        .filter_map(|(index, coeff)| (!coeff.is_zero()).then_some((index, *coeff)))
        .collect()
}

fn find_contradiction(ineqs: &[WorkingIneq]) -> Option<Certificate> {
    ineqs.iter().find(|ineq| is_contradiction(ineq)).map(|ineq| certificate_from_coeffs(&ineq.cert))
}

fn combine_certs(a: &[Rat], ca: Rat, b: &[Rat], cb: Rat) -> Option<Vec<Rat>> {
    if a.len() != b.len() {
        return None;
    }
    let mut out = Vec::with_capacity(a.len());
    for (left, right) in a.iter().zip(b.iter()) {
        let value = left.checked_mul(ca)?.checked_add(right.checked_mul(cb)?)?;
        out.push(value);
    }
    Some(out)
}

fn omega_proof(ctx: &[Formula], goal: &Formula) -> Option<Proof> {
    let mut ineqs = flatten_context(ctx)?;
    let context_len = ineqs.len();
    if context_len > 512 {
        return None;
    }
    match goal {
        Formula::Atom(Atom::Le(a, b)) => {
            ineqs.push((b.sub(a)?, true));
        }
        Formula::Atom(Atom::Lt(a, b)) => {
            ineqs.push((b.sub(a)?, false));
        }
        Formula::False => {}
        _ => return None,
    }
    let total = ineqs.len();
    let mut working: Vec<WorkingIneq> = ineqs
        .into_iter()
        .enumerate()
        .map(|(index, (lin, strict))| {
            let mut cert = vec![Rat::ZERO; total];
            cert[index] = Rat::ONE;
            WorkingIneq { lin, strict, cert }
        })
        .collect();
    if let Some(cert) = find_contradiction(&working) {
        return Some(Proof::Omega { goal: goal.clone(), cert });
    }
    let mut variables = BTreeSet::new();
    for ineq in &working {
        for name in ineq.lin.coeffs.keys() {
            variables.insert(name.clone());
        }
    }
    for variable in variables {
        let mut positive = Vec::new();
        let mut negative = Vec::new();
        let mut zero = Vec::new();
        for ineq in working {
            let coeff = ineq.lin.coeff(&variable);
            if coeff.is_positive() {
                positive.push(ineq);
            } else if coeff.is_negative() {
                negative.push(ineq);
            } else {
                zero.push(ineq);
            }
        }
        let mut next = zero;
        for pos in &positive {
            let cp = pos.lin.coeff(&variable);
            for neg in &negative {
                let cn = neg.lin.coeff(&variable);
                let m1 = cn.checked_neg()?;
                let m2 = cp;
                let lin = pos.lin.scale(m1)?.add(&neg.lin.scale(m2)?)?;
                let strict = pos.strict || neg.strict;
                let cert = combine_certs(&pos.cert, m1, &neg.cert, m2)?;
                next.push(WorkingIneq { lin, strict, cert });
                if next.len() > 512 {
                    return None;
                }
            }
        }
        if let Some(cert) = find_contradiction(&next) {
            return Some(Proof::Omega { goal: goal.clone(), cert });
        }
        working = next;
        if working.is_empty() {
            return None;
        }
    }
    let _ = context_len;
    find_contradiction(&working).map(|cert| Proof::Omega { goal: goal.clone(), cert })
}

/// Search for a proof term.  The search is untrusted; callers should pass the
/// result to [`check`] (or use [`prove_checked`]).
pub fn prove(ctx: &[Formula], goal: &Formula) -> Option<Proof> {
    prove_with_depth(ctx, goal, 12)
}

/// Search for a proof term and check it with the kernel.
#[expect(
    clippy::result_large_err,
    reason = "the kernel error carries the rejected formula for diagnostics"
)]
pub fn prove_checked(ctx: &[Formula], goal: &Formula) -> Result<Formula, KernelError> {
    prove_checked_term(ctx, goal).map(|(formula, _)| formula)
}

/// Search for a proof, check it, and return both the conclusion and the proof term.
#[expect(
    clippy::result_large_err,
    reason = "the kernel error carries the rejected formula for diagnostics"
)]
pub fn prove_checked_term(
    ctx: &[Formula],
    goal: &Formula,
) -> Result<(Formula, Proof), KernelError> {
    let proof = prove(ctx, goal).ok_or_else(|| KernelError::NoProof(goal.clone()))?;
    let conclusion = check(ctx, &proof)?;
    if conclusion != *goal {
        return Err(KernelError::GoalMismatch { expected: goal.clone(), found: conclusion });
    }
    Ok((conclusion, proof))
}

fn prove_with_depth(ctx: &[Formula], goal: &Formula, depth: usize) -> Option<Proof> {
    if depth == 0 {
        return None;
    }
    if ctx.iter().any(|formula| formula == goal) {
        return Some(Proof::Assume(goal.clone()));
    }
    if ctx.iter().any(|formula| matches!(formula, Formula::False)) {
        return Some(Proof::FalseElim(Box::new(Proof::Assume(Formula::False)), goal.clone()));
    }
    for formula in ctx {
        if let Formula::Not(inner) = formula
            && ctx.iter().any(|other| other == inner.as_ref())
        {
            return Some(Proof::FalseElim(
                Box::new(Proof::NotElim(
                    Box::new(Proof::Assume(formula.clone())),
                    Box::new(Proof::Assume((**inner).clone())),
                )),
                goal.clone(),
            ));
        }
    }
    if let Some(proof) = prove_direct(ctx, goal, depth) {
        return Some(proof);
    }
    prove_case_split(ctx, goal, depth)
}

fn prove_direct(ctx: &[Formula], goal: &Formula, depth: usize) -> Option<Proof> {
    match goal {
        Formula::True => Some(Proof::TrueIntro),
        Formula::And(a, b) => {
            let left = prove_with_depth(ctx, a, depth)?;
            let right = prove_with_depth(ctx, b, depth)?;
            Some(Proof::AndIntro(Box::new(left), Box::new(right)))
        }
        Formula::Implies(a, b) => {
            let mut inner_ctx = ctx.to_vec();
            inner_ctx.push((**a).clone());
            let proof = prove_with_depth(&inner_ctx, b, depth)?;
            Some(Proof::ImpliesIntro((**a).clone(), Box::new(proof)))
        }
        Formula::Not(a) => {
            let mut inner_ctx = ctx.to_vec();
            inner_ctx.push((**a).clone());
            let proof = prove_with_depth(&inner_ctx, &Formula::False, depth)?;
            Some(Proof::NotIntro((**a).clone(), Box::new(proof)))
        }
        Formula::Or(a, b) => {
            if let Some(left) = prove_with_depth(ctx, a, depth) {
                return Some(Proof::OrIntroL(Box::new(left), (**b).clone()));
            }
            if let Some(right) = prove_with_depth(ctx, b, depth) {
                return Some(Proof::OrIntroR((**a).clone(), Box::new(right)));
            }
            None
        }
        Formula::Atom(Atom::Eq(a, b)) => {
            let forward = prove_with_depth(ctx, &Formula::le(a.clone(), b.clone()), depth)?;
            let backward = prove_with_depth(ctx, &Formula::le(b.clone(), a.clone()), depth)?;
            Some(Proof::EqFromLe(Box::new(forward), Box::new(backward)))
        }
        Formula::Atom(Atom::Le(_, _) | Atom::Lt(_, _)) | Formula::False => omega_proof(ctx, goal),
        Formula::Atom(Atom::BoolVar(_)) => None,
    }
}

fn prove_case_split(ctx: &[Formula], goal: &Formula, depth: usize) -> Option<Proof> {
    if depth == 0 {
        return None;
    }
    for (index, formula) in ctx.iter().enumerate() {
        match formula {
            Formula::And(a, b) => {
                let mut inner_ctx = ctx.to_vec();
                inner_ctx.remove(index);
                inner_ctx.push((**a).clone());
                inner_ctx.push((**b).clone());
                if let Some(proof) = prove_with_depth(&inner_ctx, goal, depth - 1) {
                    let inner = Proof::Cut {
                        formula: (**b).clone(),
                        proof_of_formula: Box::new(Proof::AndElimR(Box::new(Proof::Assume(
                            formula.clone(),
                        )))),
                        proof_of_goal: Box::new(proof),
                    };
                    return Some(Proof::Cut {
                        formula: (**a).clone(),
                        proof_of_formula: Box::new(Proof::AndElimL(Box::new(Proof::Assume(
                            formula.clone(),
                        )))),
                        proof_of_goal: Box::new(inner),
                    });
                }
            }
            Formula::Implies(a, b) => {
                let mut base = ctx.to_vec();
                base.remove(index);
                let mut true_ctx = base.clone();
                true_ctx.push((**a).clone());
                true_ctx.push((**b).clone());
                let mut false_ctx = base;
                false_ctx.push(Formula::not((**a).clone()));
                let true_proof = prove_with_depth(&true_ctx, goal, depth - 1);
                let false_proof = prove_with_depth(&false_ctx, goal, depth - 1);
                if let (Some(true_proof), Some(false_proof)) = (true_proof, false_proof) {
                    let cut = Proof::Cut {
                        formula: (**b).clone(),
                        proof_of_formula: Box::new(Proof::ImpliesElim(
                            Box::new(Proof::Assume(formula.clone())),
                            Box::new(Proof::Assume((**a).clone())),
                        )),
                        proof_of_goal: Box::new(true_proof),
                    };
                    let when_true = Proof::ImpliesIntro((**a).clone(), Box::new(cut));
                    let when_false =
                        Proof::ImpliesIntro(Formula::not((**a).clone()), Box::new(false_proof));
                    return Some(Proof::Cases {
                        cond: (**a).clone(),
                        when_true: Box::new(when_true),
                        when_false: Box::new(when_false),
                    });
                }
            }
            Formula::Or(a, b) => {
                let mut base = ctx.to_vec();
                base.remove(index);
                let mut left_ctx = base.clone();
                left_ctx.push((**a).clone());
                let mut right_ctx = base;
                right_ctx.push((**b).clone());
                let left_proof = prove_with_depth(&left_ctx, goal, depth - 1);
                let right_proof = prove_with_depth(&right_ctx, goal, depth - 1);
                if let (Some(left_proof), Some(right_proof)) = (left_proof, right_proof) {
                    let when_left = Proof::ImpliesIntro((**a).clone(), Box::new(left_proof));
                    let when_right = Proof::ImpliesIntro((**b).clone(), Box::new(right_proof));
                    return Some(Proof::OrElim(
                        Box::new(Proof::Assume(formula.clone())),
                        Box::new(when_left),
                        Box::new(when_right),
                    ));
                }
            }
            Formula::Not(inner) => match inner.as_ref() {
                Formula::Not(a) => {
                    let mut base = ctx.to_vec();
                    base.remove(index);
                    let mut true_ctx = base.clone();
                    true_ctx.push((**a).clone());
                    let true_proof = prove_with_depth(&true_ctx, goal, depth - 1);
                    if let Some(true_proof) = true_proof {
                        let false_proof = Proof::FalseElim(
                            Box::new(Proof::NotElim(
                                Box::new(Proof::Assume(formula.clone())),
                                Box::new(Proof::Assume(Formula::not((**a).clone()))),
                            )),
                            goal.clone(),
                        );
                        let when_true = Proof::ImpliesIntro((**a).clone(), Box::new(true_proof));
                        let when_false =
                            Proof::ImpliesIntro(Formula::not((**a).clone()), Box::new(false_proof));
                        return Some(Proof::Cases {
                            cond: (**a).clone(),
                            when_true: Box::new(when_true),
                            when_false: Box::new(when_false),
                        });
                    }
                }
                Formula::Or(a, b) => {
                    let mut base = ctx.to_vec();
                    base.remove(index);
                    let mut goal_ctx = base;
                    goal_ctx.push(Formula::not((**a).clone()));
                    goal_ctx.push(Formula::not((**b).clone()));
                    if let Some(proof) = prove_with_depth(&goal_ctx, goal, depth - 1) {
                        let not_a = Proof::NotIntro(
                            (**a).clone(),
                            Box::new(Proof::NotElim(
                                Box::new(Proof::Assume(formula.clone())),
                                Box::new(Proof::OrIntroL(
                                    Box::new(Proof::Assume((**a).clone())),
                                    (**b).clone(),
                                )),
                            )),
                        );
                        let not_b = Proof::NotIntro(
                            (**b).clone(),
                            Box::new(Proof::NotElim(
                                Box::new(Proof::Assume(formula.clone())),
                                Box::new(Proof::OrIntroR(
                                    (**a).clone(),
                                    Box::new(Proof::Assume((**b).clone())),
                                )),
                            )),
                        );
                        let inner = Proof::Cut {
                            formula: Formula::not((**b).clone()),
                            proof_of_formula: Box::new(not_b),
                            proof_of_goal: Box::new(proof),
                        };
                        return Some(Proof::Cut {
                            formula: Formula::not((**a).clone()),
                            proof_of_formula: Box::new(not_a),
                            proof_of_goal: Box::new(inner),
                        });
                    }
                }
                _ => {}
            },
            _ => {}
        }
    }
    None
}
