use tsrs_proof::kernel::{Formula, Lin, Proof, Rat, check, prove_checked};

fn var(name: &str) -> Lin {
    Lin::var(name)
}

fn int(value: i128) -> Lin {
    Lin::constant(Rat::from_i128(value))
}

#[test]
fn rational_normalisation() {
    assert_eq!(Rat::new(2, 4), Rat::new(1, 2));
    assert_eq!(Rat::new(-2, -4), Rat::new(1, 2));
    assert_eq!(Rat::new(1, 0), None);
}

#[test]
fn linear_transitivity() {
    let context = vec![Formula::le(var("x"), var("y")), Formula::le(var("y"), var("z"))];
    let goal = Formula::le(var("x"), var("z"));
    assert!(prove_checked(&context, &goal).is_ok());
}

#[test]
fn linear_reflexivity() {
    assert!(prove_checked(&[], &Formula::le(var("x"), var("x"))).is_ok());
    assert!(prove_checked(&[], &Formula::le(int(0), int(1))).is_ok());
}

#[test]
fn linear_non_implication() {
    let context = vec![Formula::le(var("x"), var("y"))];
    let goal = Formula::le(var("y"), var("x"));
    assert!(prove_checked(&context, &goal).is_err());
}

#[test]
fn strict_implies_nonstrict() {
    let context = vec![Formula::lt(var("x"), var("y"))];
    let goal = Formula::le(var("x"), var("y"));
    assert!(prove_checked(&context, &goal).is_ok());
}

#[test]
fn nonstrict_does_not_imply_strict() {
    let context = vec![Formula::le(var("x"), var("y"))];
    let goal = Formula::lt(var("x"), var("y"));
    assert!(prove_checked(&context, &goal).is_err());
}

#[test]
fn equality_from_both_inequalities() {
    let context = vec![Formula::le(var("x"), var("y")), Formula::le(var("y"), var("x"))];
    let goal = Formula::eq(var("x"), var("y"));
    assert!(prove_checked(&context, &goal).is_ok());
}

#[test]
fn boolean_assumption() {
    let context = vec![Formula::bool_var("a")];
    let goal = Formula::bool_var("a");
    assert!(prove_checked(&context, &goal).is_ok());
}

#[test]
fn boolean_or_commutativity() {
    let context = vec![Formula::or(Formula::bool_var("a"), Formula::bool_var("b"))];
    let goal = Formula::or(Formula::bool_var("b"), Formula::bool_var("a"));
    assert!(prove_checked(&context, &goal).is_ok());
}

#[test]
fn boolean_implication_elimination() {
    let context = vec![
        Formula::implies(Formula::bool_var("a"), Formula::bool_var("b")),
        Formula::bool_var("a"),
    ];
    let goal = Formula::bool_var("b");
    assert!(prove_checked(&context, &goal).is_ok());
}

#[test]
fn double_negation_elimination() {
    let context = vec![Formula::not(Formula::not(Formula::bool_var("a")))];
    let goal = Formula::bool_var("a");
    assert!(prove_checked(&context, &goal).is_ok());
}

#[test]
fn not_or_elimination() {
    let context = vec![Formula::not(Formula::or(Formula::bool_var("a"), Formula::bool_var("b")))];
    let goal = Formula::not(Formula::bool_var("a"));
    assert!(prove_checked(&context, &goal).is_ok());
}

#[test]
fn invalid_assumption_is_rejected() {
    let proof = Proof::Assume(Formula::True);
    assert!(check(&[], &proof).is_err());
}

#[test]
fn invalid_omega_certificate_is_rejected() {
    let goal = Formula::le(int(1), int(0));
    let proof = Proof::Omega { goal, cert: Vec::new() };
    assert!(check(&[], &proof).is_err());
}

#[test]
fn valid_omega_certificate_is_accepted() {
    let goal = Formula::le(int(0), int(1));
    let proof = Proof::Omega { goal, cert: vec![(0, Rat::ONE)] };
    assert!(check(&[], &proof).is_ok());
}

#[test]
fn formula_and_idempotence_is_simplified() {
    let a = Formula::bool_var("a");
    assert_eq!(Formula::and(a.clone(), a.clone()), a);
}

#[test]
fn formula_or_idempotence_is_simplified() {
    let a = Formula::bool_var("a");
    assert_eq!(Formula::or(a.clone(), a.clone()), a);
}

#[test]
fn formula_double_negation_is_simplified() {
    let a = Formula::bool_var("a");
    assert_eq!(Formula::not(Formula::not(a.clone())), a);
}

#[test]
fn formula_implies_true_antecedent_is_simplified() {
    let a = Formula::bool_var("a");
    assert_eq!(Formula::implies(Formula::True, a.clone()), a);
}

#[test]
fn formula_implies_true_consequent_is_simplified() {
    let a = Formula::bool_var("a");
    assert_eq!(Formula::implies(a, Formula::True), Formula::True);
}

#[test]
fn formula_implies_false_antecedent_is_simplified() {
    let a = Formula::bool_var("a");
    assert_eq!(Formula::implies(Formula::False, a), Formula::True);
}

#[test]
fn formula_implies_false_consequent_is_simplified() {
    let a = Formula::bool_var("a");
    assert_eq!(Formula::implies(a.clone(), Formula::False), Formula::not(a));
}

#[test]
fn formula_iff_true_true_is_simplified() {
    assert_eq!(Formula::iff(Formula::True, Formula::True), Formula::True);
}

#[test]
fn formula_iff_true_false_is_simplified() {
    assert_eq!(Formula::iff(Formula::True, Formula::False), Formula::False);
}

#[test]
fn formula_iff_false_false_is_simplified() {
    assert_eq!(Formula::iff(Formula::False, Formula::False), Formula::True);
}
