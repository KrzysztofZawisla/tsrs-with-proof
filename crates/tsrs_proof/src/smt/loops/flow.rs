//! Split a structured scalar function into acyclic paths between loop heads.
//! Resuming a head always evaluates its test before reaching another cut.
use super::{BoolExpr, Env, Path, Query, Stmt, Type};
use std::collections::{BTreeMap, btree_map::Entry};

enum Node<'a> {
    End,
    Cut(usize),
    Test(&'a BoolExpr, Option<&'a str>, usize, usize),
    Scalar(&'a Stmt, usize),
    Drop(Vec<&'a str>, usize),
}

struct Head<'a> {
    test: usize,
    locals: Vec<&'a str>,
}

struct Target {
    depth: usize,
    again: usize,
    after: usize,
}

pub(super) struct Graph<'a> {
    nodes: Vec<Node<'a>>,
    heads: Vec<Head<'a>>,
    entry: usize,
}

impl<'a> Graph<'a> {
    pub(super) fn has_heads(&self) -> bool {
        !self.heads.is_empty()
    }

    pub(super) fn build(body: &'a [Stmt]) -> Result<Self, String> {
        let mut graph = Self { nodes: vec![Node::End], heads: vec![], entry: 0 };
        graph.entry = graph.block(body, 0, &mut vec![], &mut vec![])?;
        Ok(graph)
    }

    fn push(&mut self, node: Node<'a>) -> usize {
        let index = self.nodes.len();
        self.nodes.push(node);
        index
    }

    fn leave(&mut self, locals: &[&'a str], next: usize) -> usize {
        if locals.is_empty() { next } else { self.push(Node::Drop(locals.to_vec(), next)) }
    }

    // Build backwards so a break, including a labeled one, already knows
    // its continuation. At each point locals contains just the declarations
    // preceding it on this lexical path. A jump leaves every crossed scope.
    fn block(
        &mut self,
        body: &'a [Stmt],
        next: usize,
        locals: &mut Vec<&'a str>,
        targets: &mut Vec<Target>,
    ) -> Result<usize, String> {
        let base = locals.len();
        for stmt in body {
            if let Stmt::Let { name, .. } = stmt {
                locals.push(name);
            }
        }
        let mut pc = self.leave(&locals[base..], next);
        for stmt in body.iter().rev() {
            pc = match stmt {
                Stmt::Let { .. } => {
                    locals.pop();
                    self.push(Node::Scalar(stmt, pc))
                }
                Stmt::Assign { .. } | Stmt::Assert(..) | Stmt::Return(Some(_), _) => {
                    self.push(Node::Scalar(stmt, pc))
                }
                Stmt::Block(inner) => self.block(inner, pc, locals, targets)?,
                Stmt::If { cond, then_branch, else_branch } => {
                    let yes = self.block(then_branch, pc, locals, targets)?;
                    let no = self.block(else_branch, pc, locals, targets)?;
                    self.push(Node::Test(cond, None, yes, no))
                }
                Stmt::While { cond, first_var, body, .. } => {
                    let id = self.heads.len();
                    let again = self.push(Node::Cut(id));
                    self.heads.push(Head { test: 0, locals: locals.clone() });
                    targets.push(Target { depth: locals.len(), again, after: pc });
                    let enter = self.block(body, again, locals, targets)?;
                    targets.pop();
                    self.heads[id].test =
                        self.push(Node::Test(cond, first_var.as_deref(), enter, pc));
                    again
                }
                Stmt::Break | Stmt::Continue | Stmt::Jump { .. } => {
                    let (depth, breaking) = match stmt {
                        Stmt::Jump { depth, breaking } => (*depth, *breaking),
                        _ => (0, matches!(stmt, Stmt::Break)),
                    };
                    let t = targets.iter().rev().nth(depth).ok_or("missing loop target")?;
                    self.leave(&locals[t.depth..], if breaking { t.after } else { t.again })
                }
                _ => return Err("unsupported scalar loop control flow".into()),
            };
        }
        Ok(pc)
    }

    pub(super) fn start(&self, q: &mut Query<'_>, env: &Env) -> Result<Frontier, String> {
        let mut out = Frontier::default();
        self.walk(q, self.entry, (env.clone(), "true".into()), &mut out)?;
        Ok(out)
    }

    pub(super) fn resume(
        &self,
        q: &mut Query<'_>,
        id: usize,
        (mut env, guard): Path,
        out: &mut Frontier,
    ) -> Result<(), String> {
        let head = self.heads.get(id).ok_or("missing loop head")?;
        head.rename(&mut env, false)?;
        self.walk(q, head.test, (env, guard), out)
    }

    fn walk(
        &self,
        q: &mut Query<'_>,
        start: usize,
        path: Path,
        out: &mut Frontier,
    ) -> Result<(), String> {
        let mut todo = vec![(start, path)];
        while let Some((pc, (mut env, guard))) = todo.pop() {
            q.guard.clone_from(&guard);
            match &self.nodes[pc] {
                Node::End => return Err("scalar loop path falls through".into()),
                Node::Cut(id) => {
                    self.heads[*id].rename(&mut env, true)?;
                    out.arrive(q, *id, (env, guard))?;
                }
                Node::Drop(names, next) => {
                    for name in names {
                        env.remove(*name).ok_or("missing local on loop exit")?;
                    }
                    todo.push((*next, (env, guard)));
                }
                Node::Test(cond, first, yes, no) => {
                    let mut test = q.boolean(cond, &env)?;
                    if let Some(first) = first {
                        let flag = super::super::lookup(&env, first, Type::Boolean)?;
                        test = format!("(or {flag} {test})");
                    }
                    match test.as_str() {
                        "true" => todo.push((*yes, (env, guard))),
                        "false" => todo.push((*no, (env, guard))),
                        _ => {
                            let enter =
                                q.define(Type::Boolean, Some(&format!("(and {guard} {test})")))?;
                            let exit = q.define(
                                Type::Boolean,
                                Some(&format!("(and {guard} (not {test}))")),
                            )?;
                            todo.push((*yes, (env.clone(), enter)));
                            todo.push((*no, (env, exit)));
                        }
                    }
                }
                Node::Scalar(Stmt::Return(Some(value), _), _) => {
                    let (ty, result) = q.value(value, &env)?;
                    if ty != q.function.return_type {
                        return Err("SMT return type mismatch".into());
                    }
                    out.finish(q, guard, result)?;
                }
                Node::Scalar(stmt, next) => {
                    let paths = q.execute(std::slice::from_ref(*stmt), vec![(env, guard)])?;
                    let [path]: [Path; 1] =
                        paths.try_into().map_err(|_| "expected one scalar state")?;
                    todo.push((*next, path));
                }
            }
        }
        Ok(())
    }
}

impl Head<'_> {
    // A cut stores locals by lexical position. This also pairs generated
    // do/while flags whose source offsets may differ between the two files.
    fn rename(&self, env: &mut Env, save: bool) -> Result<(), String> {
        for (i, &local) in self.locals.iter().enumerate() {
            let slot = format!("#local:{i}");
            let (src, dst) = if save { (local, slot.as_str()) } else { (slot.as_str(), local) };
            let value = env.remove(src).ok_or("missing loop binding")?;
            if env.insert(dst.to_owned(), value).is_some() {
                return Err("duplicate loop binding".into());
            }
        }
        Ok(())
    }
}

// Each run starts from one concrete symbolic state. Its branch guards are
// disjoint, so a join at the same cut is an exact ite, without havoc.
#[derive(Default)]
pub(super) struct Frontier {
    pub(super) heads: BTreeMap<usize, Path>,
    pub(super) result: Option<(String, String)>,
}

impl Frontier {
    fn arrive(&mut self, q: &mut Query<'_>, id: usize, path: Path) -> Result<(), String> {
        match self.heads.entry(id) {
            Entry::Vacant(slot) => {
                slot.insert(path);
            }
            Entry::Occupied(mut slot) => {
                let (env, guard) = slot.get_mut();
                let (other, active) = path;
                super::same_shape(env, &other)?;
                for (name, (ty, value)) in env {
                    let next = &other[name].1;
                    if value != next {
                        *value = q.define(*ty, Some(&format!("(ite {active} {next} {value})")))?;
                    }
                }
                *guard = q.define(Type::Boolean, Some(&format!("(or {guard} {active})")))?;
            }
        }
        Ok(())
    }

    fn finish(&mut self, q: &mut Query<'_>, active: String, result: String) -> Result<(), String> {
        if let Some((guard, value)) = &mut self.result {
            *value = q.define(
                q.function.return_type,
                Some(&format!("(ite {active} {result} {value})")),
            )?;
            *guard = q.define(Type::Boolean, Some(&format!("(or {guard} {active})")))?;
        } else {
            self.result = Some((active, result));
        }
        Ok(())
    }

    pub(super) fn advance(&mut self, graph: &Graph<'_>, q: &mut Query<'_>) -> Result<(), String> {
        for (id, path) in std::mem::take(&mut self.heads) {
            graph.resume(q, id, path, self)?;
        }
        Ok(())
    }

    pub(super) fn difference(&self, other: &Self) -> String {
        match (&self.result, &other.result) {
            (Some((g, x)), Some((h, y))) => format!("(and {g} {h} (distinct {x} {y}))"),
            _ => "false".into(),
        }
    }
}
