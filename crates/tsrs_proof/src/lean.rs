//! Lean 4 goal export. No theorem, axiom or proof placeholder is generated.
//! Keep user proofs in a second file importing the generated module.
use std::collections::BTreeMap;
use std::fmt::Write;

use crate::ir::Program;
use crate::kernel::{Atom, Formula, Lin};
use crate::vc::Mode;

#[derive(Default)]
struct Names {
    numbers: BTreeMap<String, usize>,
    propositions: BTreeMap<String, usize>,
}

impl Names {
    fn linear(&mut self, value: &Lin) -> String {
        let mut text = format!("(({} : Rat)", value.constant);
        for (name, coefficient) in &value.coeffs {
            let next = self.numbers.len();
            let index = self.numbers.entry(name.clone()).or_insert(next);
            let _ = write!(text, " + ({coefficient} : Rat) * x{index}");
        }
        text.push(')');
        text
    }

    fn formula(&mut self, f: &Formula) -> String {
        match f {
            Formula::True => "True".to_owned(),
            Formula::False => "False".to_owned(),
            Formula::Atom(Atom::BoolVar(name)) => {
                let next = self.propositions.len();
                let index = self.propositions.entry(name.clone()).or_insert(next);
                format!("p{index}")
            }
            Formula::Atom(atom @ (Atom::Eq(a, b) | Atom::Lt(a, b) | Atom::Le(a, b))) => {
                let op = match atom {
                    Atom::Eq(..) => "=",
                    Atom::Lt(..) => "<",
                    _ => "≤",
                };
                format!("({} {op} {})", self.linear(a), self.linear(b))
            }
            Formula::Not(a) => format!("(¬ {})", self.formula(a)),
            Formula::And(a, b) | Formula::Or(a, b) | Formula::Implies(a, b) => {
                let op = match f {
                    Formula::And(..) => "∧",
                    Formula::Or(..) => "∨",
                    _ => "→",
                };
                format!("({} {op} {})", self.formula(a), self.formula(b))
            }
        }
    }
}

/// Render unsolved and solved kernel verification conditions as propositions.
/// The generated names are numeric, so input identifiers cannot inject Lean.
pub fn export(program: &Program) -> Result<String, String> {
    let mut out = String::from(
        "import Std\n\n-- Conditional goals only. Prove these in a separate module.\nnamespace TsrsGoals\n",
    );
    let mut count = 0;
    for (fi, function) in program.functions.iter().enumerate() {
        if function.trusted {
            return Err("Lean export excludes trusted declarations".to_owned());
        }
        let obligations = crate::vc::lean_obligations(function, program, Mode::Strict)?;
        for (oi, obligation) in obligations.iter().enumerate() {
            let mut names = Names::default();
            let mut conditions =
                obligation.context.iter().map(|f| names.formula(f)).collect::<Vec<_>>();
            conditions.push(names.formula(&obligation.goal));
            let _ = writeln!(
                out,
                "\n-- function {} at {}:{} / {} at {}:{}",
                function.name.escape_default(),
                function.span.line,
                function.span.column,
                obligation.name.escape_default(),
                obligation.span.line,
                obligation.span.column
            );
            for (name, i) in &names.numbers {
                let _ = writeln!(out, "-- x{i} = {}", name.escape_default());
            }
            for (name, i) in &names.propositions {
                let _ = writeln!(out, "-- p{i} = {}", name.escape_default());
            }
            let _ = writeln!(out, "def goal_{fi}_{oi} : Prop :=");
            for i in 0..names.numbers.len() {
                let _ = writeln!(out, "  ∀ (x{i} : Rat),");
            }
            for i in 0..names.propositions.len() {
                let _ = writeln!(out, "  ∀ (p{i} : Prop),");
            }
            let _ = writeln!(out, "  {}", conditions.join(" →\n  "));
            count += 1;
        }
    }
    if count == 0 {
        return Err("no kernel obligations to export".to_owned());
    }
    out.push_str("\nend TsrsGoals\n");
    Ok(out)
}
