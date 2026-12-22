//! Open, ordinary prototype graphs. Instantiate one lookup equation at
//! each observed node. The unresolved suffix is a congruent SMT function
//! of the whole heap, object and key, never a depth-bounded default.
use super::{Annotation, AnnotationKind, Builder, Kind, Result, State, Term, Ty, formula, ident};

pub(super) fn external_inputs(st: &mut State, anns: &[Annotation]) -> Result<()> {
    for a in anns.iter().filter(|a| a.kind == AnnotationKind::Requires) {
        let n = formula(&a.text)?;
        if n.kind() != Kind::CallExpression {
            continue;
        }
        let c = n.as_call_expression();
        if ident(c.expression()).as_deref() != Ok("isPrototypeNode") {
            continue;
        }
        let [arg] = c.arguments().nodes() else {
            return Err("expected one prototype node".into());
        };
        let r = st.env.get_mut(&ident(*arg)?).ok_or("missing prototype input")?;
        if !matches!(r.0, Ty::Js | Ty::External) {
            return Err("use object or unknown for a prototype node".into());
        }
        r.0 = Ty::External;
    }
    Ok(())
}
impl Builder {
    pub(super) fn parent_of(&mut self, st: &State, r: &Term) -> Result<Term> {
        if st.binder_depth != 0 {
            return Err("bind prototype nodes outside quantifiers".into());
        }
        let x = r.js()?;
        self.check(st, &format!("(protoNode {x})"));
        let p = self.define("V", &format!("(parentOf {x})"));
        self.assume(&format!("(=> (protoNode {x}) (and (>= (height {x}) 0) (or (= {p} nil) (and (protoNode {p}) (>= (height {p}) 0) (< (height {p}) (height {x}))))))"));
        Ok(Term(Ty::External, p))
    }
    pub(super) fn external_cell(
        &mut self,
        st: &State,
        r: &Term,
        key: &str,
        own: bool,
    ) -> Result<String> {
        self.parent_of(st, r)?;
        let heap = &st.heap;
        if own {
            return Ok(format!(
                "(ite (= {} (obj objectProto)) hole (select {} {key}))",
                r.1,
                st.cells(r)
            ));
        }
        let domain = self.define("Bool", &Self::data_key(key));
        // A visible ancestor may have just changed through another alias.
        // Instantiate its equation in this heap even if nobody read it.
        for node in std::iter::once(r).chain(
            st.env.values().filter(|v| matches!(v.0, Ty::External | Ty::Record) && v.1 != r.1),
        ) {
            let x = &node.1;
            let parent = format!("(parentOf {x})");
            let slot =
                format!("(ite (= {x} (obj objectProto)) hole (select {} {key}))", st.cells(node));
            let tail = format!(
                "(ite (or (= {parent} nil) (= {parent} (obj objectProto))) hole (inherited {heap} {parent} {key}))"
            );
            self.assume(&format!("(=> (and (protoNode {x}) {domain}) (= (inherited {heap} {x} {key}) (ite (= {slot} hole) {tail} {slot})))"));
        }
        Ok(self.define("V", &format!("(inherited {heap} {} {key})", r.1)))
    }
    pub(super) fn external_op(
        &mut self,
        st: &mut State,
        r: &Term,
        op: &str,
        args: &[Term],
    ) -> Result<Term> {
        if op == "getPrototypeOf" {
            return self.parent_of(st, r);
        }
        let key = &args.first().ok_or("missing external key")?.1;
        match op {
            "get" => {
                Ok(Term(Ty::Js, format!("(readCell {})", self.external_cell(st, r, key, false)?)))
            }
            "has" => Ok(Term(
                Ty::Bool,
                format!("(distinct {} hole)", self.external_cell(st, r, key, false)?),
            )),
            "set" | "deleteProperty" => {
                let _ = self.parent_of(st, r)?;
                if op == "set"
                    && let Some(receiver) = args.get(2)
                {
                    return self.own_write(st, receiver, key, &args[1]);
                }
                self.check(st, &format!("(distinct {} (obj objectProto))", r.1));
                let v = if op == "set" { args[1].js()? } else { "hole".into() };
                self.update(st, r, &format!("(store {} {key} {v})", st.cells(r)), &st.size(r));
                Ok(Term(Ty::Bool, "true".into()))
            }
            _ => Err("unsupported external prototype operation".into()),
        }
    }
}
