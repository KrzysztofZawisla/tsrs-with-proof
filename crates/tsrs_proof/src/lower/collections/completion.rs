//! Abrupt completions retain the live heap and are unwound in lexical order.
use super::{
    Annotation, AnnotationKind, Builder, Node, P, Result, State, Term, Ty, check_binding, formula,
    ident,
};

enum Completion {
    Normal,
    Return(Term),
    Throw(Term),
    Transfer(usize, bool),
}

impl Builder {
    // When leaving a handler, discard only its lexical environment.
    pub(super) fn unwind(&mut self, mark: usize, caller: &State) {
        for (err, _) in &mut self.errors[mark..] {
            err.env.clone_from(&caller.env);
        }
    }
    pub(super) fn type_guard(&mut self, st: &mut State, ok: &str) {
        let mut bad = st.clone();
        bad.path = self.define("Bool", &format!("(and {} (not {ok}))", st.path));
        let error = self.allocate(&mut bad, Ty::TypeError, "((as const Cells) hole)", "0");
        self.errors.push((bad, error));
        st.path = self.define("Bool", &format!("(and {} {ok})", st.path));
    }
    pub(super) fn check_signals(&mut self, mark: usize, anns: &[Annotation]) -> Result<()> {
        let clauses = anns
            .iter()
            .filter(|a| a.kind == AnnotationKind::Signals)
            .map(|a| formula(&a.text))
            .collect::<Result<Vec<_>>>()?;
        let spec = self.spec;
        self.spec = true;
        for (mut err, value) in self.errors.split_off(mark) {
            err.env.insert("exception".into(), value);
            if clauses.is_empty() {
                self.check(&err, "false");
            }
            for &clause in &clauses {
                let ok = self.cond(&err, clause)?;
                self.check(&err, &ok);
            }
        }
        self.spec = spec;
        Ok(())
    }
    pub(super) fn try_block(&mut self, st: State, n: P<Node>) -> Result<Vec<State>> {
        let t = n.as_try_statement();
        let env = st.env.clone();
        let mark = self.errors.len();
        let pending = self.returns.len();
        let prev = self.defer;
        let loops = self
            .iterations
            .iter()
            .map(|it| (it.breaks.len(), it.continues.len()))
            .collect::<Vec<_>>();
        if t.finally_block().is_some() {
            self.defer = Some(self.exits.len());
        }
        let mut paths = self.block(st, t.try_block())?;
        if let Some(catch) = t.catch_clause() {
            let catch = catch.as_catch_clause();
            let id = catch
                .variable_declaration()
                .map(|d| ident(d.as_variable_declaration().name()))
                .transpose()?;
            for (mut err, value) in self.errors.split_off(mark) {
                err.env.retain(|name, _| env.contains_key(name));
                if let Some(name) = &id {
                    check_binding(name)?;
                    if err.env.insert(name.clone(), value).is_some() {
                        return Err("shadowed catch binding".into());
                    }
                }
                paths.extend(self.block(err, catch.block())?);
            }
        }
        for state in &mut paths {
            state.env.retain(|name, _| env.contains_key(name));
        }
        let Some(finally) = t.finally_block() else {
            return Ok(paths);
        };
        self.defer = prev;
        let mut work = paths.into_iter().map(|s| (s, Completion::Normal)).collect::<Vec<_>>();
        work.extend(
            self.errors.split_off(mark).into_iter().map(|(s, v)| (s, Completion::Throw(v))),
        );
        work.extend(
            self.returns.split_off(pending).into_iter().map(|(s, v)| (s, Completion::Return(v))),
        );
        for (i, (b, c)) in loops.into_iter().enumerate() {
            let it = &mut self.iterations[i];
            work.extend(
                it.breaks.split_off(b).into_iter().map(|s| (s, Completion::Transfer(i, true))),
            );
            work.extend(
                it.continues.split_off(c).into_iter().map(|s| (s, Completion::Transfer(i, false))),
            );
        }
        let mut normal = Vec::new();
        for (mut state, outcome) in work {
            state.env.retain(|name, _| env.contains_key(name));
            // An abrupt completion of finally replaces the pending one.
            for exit in self.block(state, finally)? {
                match &outcome {
                    Completion::Normal => normal.push(exit),
                    Completion::Throw(v) => self.errors.push((exit, v.clone())),
                    Completion::Return(v) => self.finish(exit, v.clone())?,
                    Completion::Transfer(i, true) => self.iterations[*i].breaks.push(exit),
                    Completion::Transfer(i, false) => self.iterations[*i].continues.push(exit),
                }
            }
        }
        Ok(normal)
    }
}
