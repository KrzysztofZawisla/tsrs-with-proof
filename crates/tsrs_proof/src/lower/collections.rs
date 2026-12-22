//! SMT model for open inputs. All references address the same heap.
//! Generated variables are independent of source identifiers.
use super::{
    Annotation, AnnotationKind, ExternalModuleIndicatorOptions, Kind, Node, P, Path, ScriptKind,
    SourceFile, SourceFileParseOptions, Type, annotations_for_node, is_async_function,
    parse_source_file, skip_type_parentheses, string_literal_value,
};
use std::collections::BTreeMap;
use std::fmt::Write as _;

type Result<T> = std::result::Result<T, String>;

const PRELUDE: &str = r"
(set-option :timeout 8000)
(set-option :produce-models false)
(set-logic ALL)
(define-sort F () (_ FloatingPoint 11 53))
(declare-datatypes () ((V undef nil hole (num (fpv F)) (bit (bv Bool)) (txt (sv String)) (obj (addr Int)) (idx (iv Int)) (opaque (tag Int)))))
(define-sort Cells () (Array V V))
(define-sort Heap () (Array Int Cells))
(define-sort Sizes () (Array Int Int))
(define-sort Order () (Array Int (Array V Int)))
; A new insertion has a positive stamp. Incoming orders can always be
; reindexed into nonpositive integers without changing their comparisons.
(define-fun unstamped () Order ((as const Order) ((as const (Array V Int)) 0)))
(declare-const order0 Order)
(declare-const h0 Heap)
(declare-const s0 Sizes)
(declare-fun kind (Int) Int)
(define-fun data ((x V)) Bool (not (or (= x hole) ((_ is idx) x))))
(define-fun key ((x V)) V (ite (= x (num (_ -zero 11 53))) (num (_ +zero 11 53)) x))
(define-fun eq ((x V) (y V)) Bool (and (= (key x) (key y)) (distinct x (num (_ NaN 11 53)))))
(define-fun readCell ((x V)) V (ite (= x hole) undef x))
(define-fun number ((n Int)) V (num ((_ to_fp 11 53) RNE (to_real n))))
(define-fun index ((x V)) Int (bv2int ((_ fp.to_ubv 32) RTZ (fpv x))))
; 0x41efffffffe00000 is binary64 2^32 - 1, the first non-index length.
; Stay in FP/BV here. A round trip through Real impedes quantifier solving.
(define-fun legal ((x V)) Bool
  (and ((_ is num) x)
       (fp.eq (fpv x) (fp.roundToIntegral RTZ (fpv x)))
       (fp.geq (fpv x) (_ +zero 11 53))
       (fp.lt (fpv x) ((_ to_fp 11 53) #x41efffffffe00000))
       (<= 0 (index x)) (< (index x) 4294967295)))
";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Ty {
    Array,
    Record,
    Map,
    Set,
    Js,
    Bound,
    Bool,
    Integer,
    Literal,
    Count,
}
#[derive(Clone)]
struct Term(Ty, String);
impl Term {
    fn js(&self) -> Result<String> {
        Ok(match self.0 {
            Ty::Bool => format!("(bit {})", self.1),
            Ty::Integer => {
                return Err("mathematical index used as JS value; use asNumber(i)".into());
            }
            Ty::Literal | Ty::Count => format!("(number {})", self.1),
            _ => self.1.clone(),
        })
    }
    fn address(&self) -> String {
        format!("(addr {})", self.1)
    }
}
fn ident(n: P<Node>) -> Result<String> {
    if n.kind() != Kind::Identifier {
        return Err("expected simple name".into());
    }
    Ok(n.as_identifier().text().to_owned())
}
fn field(n: P<Node>) -> Result<String> {
    let name = super::finite::key(n)?;
    let mut encoded = String::new();
    for unit in name.encode_utf16() {
        let _ = write!(encoded, "{unit:04x}");
    }
    Ok(format!("(txt \"{encoded}\")"))
}

fn shape(n: P<Node>) -> Ty {
    let n = skip_type_parentheses(n);
    match n.kind() {
        Kind::TypeLiteral => Ty::Record,
        Kind::ArrayType => Ty::Array,
        Kind::TypeOperator if n.as_type_operator_node().operator == Kind::ReadonlyKeyword => {
            shape(n.as_type_operator_node().type_)
        }
        Kind::TypeReference => match ident(n.as_type_reference_node().type_name()).as_deref() {
            Ok("Map" | "ReadonlyMap") => Ty::Map,
            Ok("Set" | "ReadonlySet") => Ty::Set,
            Ok("Array" | "ReadonlyArray") => Ty::Array,
            _ => Ty::Js,
        },
        _ => Ty::Js,
    }
}
pub(super) fn signature(n: P<Node>) -> Type {
    super::lower_type(n).unwrap_or(Type::Record)
}

#[derive(Clone)]
struct State {
    binder_depth: usize,
    env: BTreeMap<String, Term>,
    heap: String,
    sizes: String,
    order: String,
    base_order: String,
    path: String,
}
impl State {
    fn rank(&self, r: &Term, k: &str) -> String {
        let addr = r.address();
        let stamp = format!("(select (select {} {addr}) (key {k}))", self.order);
        format!(
            "(ite (> {stamp} 0) {stamp} (- (abs (select (select {} {addr}) (key {k})))))",
            self.base_order
        )
    }
    fn size(&self, receiver: &Term) -> String {
        format!("(select {} {})", self.sizes, receiver.address())
    }
    fn cells(&self, receiver: &Term) -> String {
        format!("(select {} {})", self.heap, receiver.address())
    }
    fn slot(&self, receiver: &Term, key: &str) -> String {
        let cells = self.cells(receiver);
        let size = self.size(receiver);
        if receiver.0 == Ty::Array {
            format!("(ite (and (<= 0 {key}) (< {key} {size})) (select {cells} (idx {key})) hole)")
        } else {
            format!("(select {cells} (key {key}))")
        }
    }
}

struct Builder {
    file: P<SourceFile>,
    script: String,
    next: usize,
    failures: Vec<String>,
    entry: State,
    post: Vec<P<Node>>,
    calls: Vec<String>,
    exits: Vec<Vec<(State, Term)>>,
    spec: bool,
    fuel: usize,
}
fn formula(text: &str) -> Result<P<Node>> {
    let name = "/collection-spec.ts".to_owned();
    let file = parse_source_file(
        SourceFileParseOptions {
            file_name: name.clone(),
            path: Path::new(name),
            external_module_indicator_options: ExternalModuleIndicatorOptions::default(),
        },
        &format!("({text});"),
        ScriptKind::TS,
    );
    let [stmt] = file.statements.nodes() else {
        return Err("expected a single contract expression".into());
    };
    if !file.diagnostics().is_empty() || stmt.kind() != Kind::ExpressionStatement {
        return Err(format!("invalid collection contract: {text}"));
    }
    Ok(stmt.as_expression_statement().expression())
}
fn check_binding(name: &str) -> Result<()> {
    if matches!(
        name,
        "undefined" | "NaN" | "Infinity" | "result" | "Object" | "Number" | "Map" | "Set" | "Array"
    ) {
        return Err(format!("reserved collection binding {name}"));
    }
    Ok(())
}
impl Builder {
    fn fresh(&mut self) -> String {
        self.next += 1;
        format!("v{}", self.next)
    }
    fn define(&mut self, sort: &str, expr: &str) -> String {
        let name = self.fresh();
        let _ = writeln!(self.script, "(define-fun {name} () {sort} {expr})");
        name
    }
    fn assume(&mut self, expr: &str) {
        let _ = writeln!(self.script, "(assert {expr})");
    }
    fn check(&mut self, st: &State, expr: &str) {
        self.failures.push(format!("(and {} (not {expr}))", st.path));
    }
    fn spend(&mut self) -> Result<()> {
        self.fuel = self.fuel.checked_sub(1).ok_or("collection path budget exceeded")?;
        if self.script.len() > 2_000_000 {
            return Err("collection query too large".into());
        }
        Ok(())
    }
    fn boolean(&mut self, st: &State, v: &Term) -> Result<String> {
        if v.0 == Ty::Bool {
            return Ok(v.1.clone());
        }
        let x = v.js()?;
        self.check(st, &format!("((_ is bit) {x})"));
        Ok(format!("(bv {x})"))
    }
    fn cond(&mut self, st: &State, n: P<Node>) -> Result<String> {
        let v = self.expr(st, n)?;
        self.boolean(st, &v)
    }
    fn index(&mut self, st: &State, v: &Term) -> Result<String> {
        if matches!(v.0, Ty::Integer | Ty::Literal | Ty::Count) {
            if !self.spec {
                self.check(st, &format!("(and (<= 0 {}) (< {} 4294967295))", v.1, v.1));
            }
            return Ok(v.1.clone());
        }
        let x = v.js()?;
        self.check(st, &format!("(legal {x})"));
        Ok(format!("(index {x})"))
    }
    fn quantified(&mut self, st: &State, name: &str, args: &[P<Node>]) -> Result<Term> {
        let (binder, body, range) = match args {
            [id, body] => (id, body, None),
            [id, lo, hi, body] if !name.ends_with("Value") => {
                let mut bound = |n| {
                    let x = self.expr(st, n)?;
                    match x.0 {
                        Ty::Integer | Ty::Literal | Ty::Count => Ok(x.1),
                        _ => Err("expected an integer bound or array length".to_owned()),
                    }
                };
                (id, body, Some((bound(*lo)?, bound(*hi)?)))
            }
            _ => return Err("expected quantifier(name, condition) or integer range".into()),
        };
        let id = ident(*binder)?;
        check_binding(&id)?;
        let mut inner = st.clone();
        // Canonical names let Z3 share equivalent quantified reads.
        let sym = format!("q{}", st.binder_depth);
        inner.binder_depth += 1;
        let (ty, sort, domain) = if name.ends_with("Value") {
            (Ty::Bound, "V", format!("(data {sym})"))
        } else {
            let guard = range.map_or_else(
                || "true".to_owned(),
                |(lo, hi)| format!("(and (<= {lo} {sym}) (< {sym} {hi}))"),
            );
            (Ty::Integer, "Int", guard)
        };
        if inner.env.insert(id, Term(ty, sym.clone())).is_some() {
            return Err("quantifier shadows an existing binding".into());
        }
        inner.path = format!("(and {} {domain})", st.path);
        let start = self.failures.len();
        let condition = self.cond(&inner, *body)?;
        // A partial operation must be defined for every relevant binder,
        // even in an existential. Keep the binder scoped in safety goals.
        for fail in &mut self.failures[start..] {
            *fail = format!("(exists (({sym} {sort})) {fail})");
        }
        let q = if name.starts_with("forall") {
            format!("(forall (({sym} {sort})) (=> {domain} {condition}))")
        } else {
            format!("(exists (({sym} {sort})) (and {domain} {condition}))")
        };
        Ok(Term(Ty::Bool, q))
    }
    fn expr(&mut self, st: &State, node: P<Node>) -> Result<Term> {
        self.spend()?;
        let v = self.inner(st, node)?;
        if v.1.len() > 200_000 {
            return Err("collection expression too large".into());
        }
        Ok(v)
    }
    // A reference obtained from another collection has no trusted static tag.
    // Prove the required runtime kind before accessing its shared storage.
    fn receiver(&mut self, st: &State, node: P<Node>, op: &str) -> Result<Term> {
        let r = self.expr(st, node)?;
        if !matches!(r.0, Ty::Js | Ty::Bound) {
            return Ok(r);
        }
        let (ty, tag) = match op {
            "field" => (Ty::Record, "4"),
            "get" | "set" => (Ty::Map, "2"),
            "add" => (Ty::Set, "3"),
            "size" | "has" | "delete" | "clear" => (Ty::Map, "either"),
            "length" | "index" | "push" | "pop" | "includes" | "every" | "some" | "map" => {
                (Ty::Array, "1")
            }
            _ => return Err(format!("unsupported symbolic operation {op}")),
        };
        let addr = r.address();
        let kind = if tag == "either" {
            format!("(or (= (kind {addr}) 2) (= (kind {addr}) 3))")
        } else {
            format!("(= (kind {addr}) {tag})")
        };
        self.check(st, &format!("(and ((_ is obj) {}) {kind})", r.1));
        Ok(Term(ty, r.1))
    }
    fn inner(&mut self, st: &State, n: P<Node>) -> Result<Term> {
        match n.kind() {
            Kind::ParenthesizedExpression => {
                self.expr(st, n.as_parenthesized_expression().expression())
            }
            Kind::NonNullExpression => self.expr(st, n.as_non_null_expression().expression()),
            Kind::AsExpression if !self.spec => self.expr(st, n.as_as_expression().expression()),
            Kind::Identifier => {
                let name = ident(n)?;
                if !self.spec && st.env.get(&name).is_some_and(|v| v.0 == Ty::Integer) {
                    return Err("invariant index is specification-only".into());
                }
                match name.as_str() {
                    "undefined" => Ok(Term(Ty::Js, "undef".into())),
                    "NaN" => Ok(Term(Ty::Js, "(num (_ NaN 11 53))".into())),
                    "Infinity" => Ok(Term(Ty::Js, "(num (_ +oo 11 53))".into())),
                    _ => st
                        .env
                        .get(&name)
                        .cloned()
                        .ok_or_else(|| format!("unknown collection name {name}")),
                }
            }
            Kind::NullKeyword => Ok(Term(Ty::Js, "nil".into())),
            Kind::TrueKeyword | Kind::FalseKeyword => {
                Ok(Term(Ty::Bool, (n.kind() == Kind::TrueKeyword).to_string()))
            }
            Kind::StringLiteral => {
                let text = string_literal_value(n).ok_or("invalid string")?;
                let mut encoded = String::new();
                for unit in text.encode_utf16() {
                    let _ = write!(encoded, "{unit:04x}");
                }
                Ok(Term(Ty::Js, format!("(txt \"{encoded}\")")))
            }
            Kind::NumericLiteral => {
                let text = n.as_numeric_literal().text();
                if let Ok(i) = text.parse::<u64>()
                    && i <= 9_007_199_254_740_991
                {
                    return Ok(Term(Ty::Literal, i.to_string()));
                }
                let f = text.parse::<f64>().map_err(|_| "invalid numeric literal")?;
                Ok(Term(Ty::Js, format!("(num ((_ to_fp 11 53) #x{:016x}))", f.to_bits())))
            }
            Kind::PropertyAccessExpression => {
                let p = n.as_property_access_expression();
                let name = ident(p.name())?;
                let op = if matches!(name.as_str(), "length" | "size") {
                    name.as_str()
                } else {
                    "field"
                };
                let x = self.receiver(st, p.expression(), op)?;
                match (x.0, ident(p.name())?.as_str()) {
                    (Ty::Record, _) => Ok(Term(
                        Ty::Js,
                        format!("(readCell (select {} {}))", st.cells(&x), field(p.name())?),
                    )),
                    (Ty::Array, "length") => Ok(Term(Ty::Count, st.size(&x))),
                    (Ty::Map | Ty::Set, "size") => {
                        Ok(Term(Ty::Js, format!("(number {})", st.size(&x))))
                    }
                    _ => Err("expected collection size or array length".into()),
                }
            }
            Kind::ElementAccessExpression => {
                let a = n.as_element_access_expression();
                let x = self.receiver(st, a.expression(), "index")?;
                if x.0 != Ty::Array {
                    return Err("indexing requires an array".into());
                }
                let value = self.expr(st, a.argument_expression())?;
                let i = self.index(st, &value)?;
                Ok(Term(Ty::Js, format!("(readCell {})", st.slot(&x, &i))))
            }
            Kind::BinaryExpression => self.binary(st, n),
            Kind::PrefixUnaryExpression => {
                let a = n.as_prefix_unary_expression();
                let x = self.expr(st, a.operand())?;
                match a.operator() {
                    Kind::ExclamationToken => {
                        Ok(Term(Ty::Bool, format!("(not {})", self.boolean(st, &x)?)))
                    }
                    Kind::MinusToken if self.spec && x.0 == Ty::Literal && x.1 != "0" => {
                        Ok(Term(Ty::Literal, format!("(- {})", x.1)))
                    }
                    Kind::MinusToken if x.0 == Ty::Integer => {
                        Ok(Term(Ty::Integer, format!("(- {})", x.1)))
                    }
                    Kind::MinusToken => {
                        let v = x.js()?;
                        self.check(st, &format!("((_ is num) {v})"));
                        Ok(Term(Ty::Js, format!("(num (fp.neg (fpv {v})))")))
                    }
                    _ => Err("unsupported unary operation".into()),
                }
            }
            Kind::ConditionalExpression => {
                let c = n.as_conditional_expression();
                let cond = self.cond(st, c.condition())?;
                let mut branch = st.clone();
                branch.path = format!("(and {} {cond})", st.path);
                let a = self.expr(&branch, c.when_true())?;
                branch.path = format!("(and {} (not {cond}))", st.path);
                let b = self.expr(&branch, c.when_false())?;
                let ty = if a.0 == b.0 && matches!(a.0, Ty::Array | Ty::Map | Ty::Set) {
                    a.0
                } else {
                    Ty::Js
                };
                Ok(Term(ty, format!("(ite {cond} {} {})", a.js()?, b.js()?)))
            }
            Kind::CallExpression => self.call(st, n),
            _ => Err(format!("unsupported symbolic expression {:?}", n.kind())),
        }
    }
    fn binary(&mut self, st: &State, n: P<Node>) -> Result<Term> {
        use Kind::{
            AmpersandAmpersandToken as And, AsteriskToken as Mul, BarBarToken as Or,
            EqualsEqualsEqualsToken as Eq, EqualsEqualsToken as LooseEq,
            ExclamationEqualsEqualsToken as Ne, ExclamationEqualsToken as LooseNe,
            GreaterThanEqualsToken as Ge, GreaterThanToken as Gt, LessThanEqualsToken as Le,
            LessThanToken as Lt, MinusToken as Sub, PlusToken as Add, SlashToken as Div,
        };
        let expr = n.as_binary_expression();
        let op = expr.operator_token().kind();
        let left = self.expr(st, expr.left())?;
        if matches!(op, And | Or) {
            let a = self.boolean(st, &left)?;
            let mut active = st.clone();
            let (guard, join) =
                if op == And { (a.clone(), "and") } else { (format!("(not {a})"), "or") };
            active.path = format!("(and {} {guard})", st.path);
            let b = self.cond(&active, expr.right())?;
            return Ok(Term(Ty::Bool, format!("({join} {a} {b})")));
        }
        let right = self.expr(st, expr.right())?;
        if left.0 == Ty::Bool && right.0 == Ty::Bool && matches!(op, Eq | Ne | LooseEq | LooseNe) {
            let oper = if matches!(op, Eq | LooseEq) { "=" } else { "distinct" };
            return Ok(Term(Ty::Bool, format!("({oper} {} {})", left.1, right.1)));
        }
        let integer = |t: &Term| matches!(t.0, Ty::Integer | Ty::Literal | Ty::Count);
        if integer(&left)
            && integer(&right)
            && (left.0 == Ty::Integer
                || right.0 == Ty::Integer
                || !matches!(op, Add | Sub | Mul | Div))
        {
            let oper = match op {
                Eq | LooseEq => "=",
                Ne | LooseNe => "distinct",
                Lt => "<",
                Le => "<=",
                Gt => ">",
                Ge => ">=",
                Add => "+",
                Sub => "-",
                Mul => "*",
                _ => return Err("unsupported integer operator".into()),
            };
            let ty = if matches!(op, Add | Sub | Mul) { Ty::Integer } else { Ty::Bool };
            return Ok(Term(ty, format!("({oper} {} {})", left.1, right.1)));
        }
        if op == Kind::InKeyword && right.0 == Ty::Array {
            let i = self.index(st, &left)?;
            return Ok(Term(Ty::Bool, format!("(distinct {} hole)", st.slot(&right, &i))));
        }
        let a = left.js()?;
        let b = right.js()?;
        if matches!(op, Eq | Ne | LooseEq | LooseNe) {
            let mut equal = format!("(eq {a} {b})");
            if matches!(op, LooseEq | LooseNe) {
                if matches!(a.as_str(), "nil" | "undef") || matches!(b.as_str(), "nil" | "undef") {
                    equal = format!(
                        "(and (or (= {a} nil) (= {a} undef)) (or (= {b} nil) (= {b} undef)))"
                    );
                } else if !self.spec {
                    return Err("use strict equality for JS values".into());
                }
            }
            if matches!(op, Ne | LooseNe) {
                equal = format!("(not {equal})");
            }
            return Ok(Term(Ty::Bool, equal));
        }
        let oper = match op {
            Lt => "lt",
            Le => "leq",
            Gt => "gt",
            Ge => "geq",
            Add => "add",
            Sub => "sub",
            Mul => "mul",
            Div => "div",
            _ => return Err(format!("unsupported symbolic operator {op:?}")),
        };
        self.check(st, &format!("(and ((_ is num) {a}) ((_ is num) {b}))"));
        if matches!(op, Add | Sub | Mul | Div) {
            Ok(Term(Ty::Js, format!("(num (fp.{oper} RNE (fpv {a}) (fpv {b})))")))
        } else {
            Ok(Term(Ty::Bool, format!("(fp.{oper} (fpv {a}) (fpv {b}))")))
        }
    }
    fn call(&mut self, st: &State, n: P<Node>) -> Result<Term> {
        let c = n.as_call_expression();
        let args = c.arguments().nodes();
        if self.spec && c.expression().kind() == Kind::Identifier {
            let name = ident(c.expression())?;
            match (name.as_str(), args) {
                ("forall" | "exists" | "forallValue" | "existsValue", _) => {
                    return self.quantified(st, &name, args);
                }
                ("old", [arg]) => {
                    let mut before = self.entry.clone();
                    before.binder_depth = st.binder_depth;
                    for (id, x) in &st.env {
                        if matches!(x.0, Ty::Integer | Ty::Bound) {
                            before.env.insert(id.clone(), x.clone());
                        }
                    }
                    before.path.clone_from(&st.path);
                    return self.expr(&before, *arg);
                }
                ("before", [obj, a, b]) => {
                    let r = self.expr(st, *obj)?;
                    if !matches!(r.0, Ty::Map | Ty::Set) {
                        return Err("before expects a Map or Set".into());
                    }
                    let a = self.expr(st, *a)?.js()?;
                    let b = self.expr(st, *b)?.js()?;
                    return Ok(Term(
                        Ty::Bool,
                        format!(
                            "(and (distinct {} hole) (distinct {} hole) (< {} {}))",
                            st.slot(&r, &a),
                            st.slot(&r, &b),
                            st.rank(&r, &a),
                            st.rank(&r, &b)
                        ),
                    ));
                }
                ("asIndex", [arg]) => {
                    let value = self.expr(st, *arg)?;
                    if value.0 == Ty::Integer {
                        return Err("asIndex expects a JS number".into());
                    }
                    let x = value.js()?;
                    self.check(st, &format!("(legal {x})"));
                    return Ok(Term(Ty::Integer, format!("(index {x})")));
                }
                ("isArray" | "isMap" | "isSet" | "isRecord", [arg]) => {
                    let value = self.expr(st, *arg)?.js()?;
                    let k = match name.as_str() {
                        "isArray" => 1,
                        "isMap" => 2,
                        "isRecord" => 4,
                        _ => 3,
                    };
                    return Ok(Term(
                        Ty::Bool,
                        format!("(and ((_ is obj) {value}) (= (kind (addr {value})) {k}))"),
                    ));
                }
                ("isIndex", [arg]) => {
                    let x = self.expr(st, *arg)?.js()?;
                    return Ok(Term(Ty::Bool, format!("(legal {x})")));
                }
                ("asNumber", [arg]) => {
                    let x = self.expr(st, *arg)?;
                    if x.0 != Ty::Integer {
                        return Err("asNumber requires a mathematical integer".into());
                    }
                    return Ok(Term(Ty::Js, format!("(number {})", x.1)));
                }
                ("isNumber" | "isObject" | "isString" | "isBoolean", [arg]) => {
                    let ty = match name.as_str() {
                        "isNumber" => "num",
                        "isString" => "txt",
                        "isBoolean" => "bit",
                        _ => "obj",
                    };
                    return Ok(Term(
                        Ty::Bool,
                        format!("((_ is {ty}) {})", self.expr(st, *arg)?.js()?),
                    ));
                }
                ("sameValueZero" | "sameValue", [a, b]) => {
                    let x = self.expr(st, *a)?.js()?;
                    let y = self.expr(st, *b)?.js()?;
                    return Ok(Term(
                        Ty::Bool,
                        if name == "sameValue" {
                            format!("(= {x} {y})")
                        } else {
                            format!("(= (key {x}) (key {y}))")
                        },
                    ));
                }
                _ => return Err("unknown collection specification operation".into()),
            }
        }
        if c.expression().kind() != Kind::PropertyAccessExpression {
            return Err("expected a collection method".into());
        }
        let p = c.expression().as_property_access_expression();
        let method = ident(p.name())?;
        if p.expression().kind() == Kind::Identifier {
            match (ident(p.expression())?.as_str(), method.as_str(), args) {
                ("Object", "is", [a, b]) => {
                    let x = self.expr(st, *a)?.js()?;
                    let y = self.expr(st, *b)?.js()?;
                    return Ok(Term(Ty::Bool, format!("(= {x} {y})")));
                }
                ("Number", "isNaN", [a]) => {
                    return Ok(Term(
                        Ty::Bool,
                        format!("(= {} (num (_ NaN 11 53)))", self.expr(st, *a)?.js()?),
                    ));
                }
                _ => {}
            }
        }
        let r = self.receiver(st, p.expression(), &method)?;
        match (r.0, method.as_str(), args) {
            (Ty::Set | Ty::Map, "has", [arg]) | (Ty::Map, "get", [arg]) => {
                let k = self.expr(st, *arg)?.js()?;
                let slot = st.slot(&r, &k);
                if method == "has" {
                    Ok(Term(Ty::Bool, format!("(distinct {slot} hole)")))
                } else {
                    Ok(Term(Ty::Js, format!("(readCell {slot})")))
                }
            }
            (Ty::Array, "every" | "some", [arrow]) => {
                self.predicate(st, &r, *arrow, method == "every")
            }
            (Ty::Array, "includes", [arg]) => {
                let x = self.expr(st, *arg)?.js()?;
                let i = format!("q{}", st.binder_depth);
                let slot = st.slot(&r, &i);
                Ok(Term(
                    Ty::Bool,
                    format!(
                        "(exists (({i} Int)) (and (and (<= 0 {i}) (< {i} {})) (= (key (readCell {slot})) (key {x}))))",
                        st.size(&r)
                    ),
                ))
            }
            _ => Err(format!("unsupported symbolic read {method}")),
        }
    }
    // The expression callback is pure. Holes are skipped by every/some;
    // includes above deliberately visits them as undefined.
    fn predicate(&mut self, st: &State, r: &Term, arrow: P<Node>, all: bool) -> Result<Term> {
        let (i, domain, cond) = self.callback(st, r, arrow, false)?;
        Ok(Term(
            Ty::Bool,
            if all {
                format!("(forall (({i} Int)) (=> {domain} {cond}))")
            } else {
                format!("(exists (({i} Int)) (and {domain} {cond}))")
            },
        ))
    }
    fn callback(
        &mut self,
        st: &State,
        r: &Term,
        arrow: P<Node>,
        map: bool,
    ) -> Result<(String, String, String)> {
        if arrow.kind() != Kind::ArrowFunction || arrow.modifiers().is_some() {
            return Err("use a synchronous expression arrow".into());
        }
        let i = self.fresh();
        let slot = st.slot(r, &i);
        let domain = format!("(distinct {slot} hole)");
        let mut inner = st.clone();
        let values = [Term(Ty::Js, slot), Term(Ty::Count, i.clone()), r.clone()];
        let mut names = Vec::new();
        for (index, param) in arrow.parameters().iter().enumerate() {
            let p = param.as_parameter_declaration();
            let id = ident(p.name())?;
            check_binding(&id)?;
            if p.initializer().is_some()
                || p.dot_dot_dot_token().is_some()
                || names.contains(&id)
                || self.spec && st.env.contains_key(&id)
            {
                return Err("unsupported callback parameter".into());
            }
            names.push(id.clone());
            inner.env.insert(id, values.get(index).ok_or("too many callback parameters")?.clone());
        }
        inner.path = format!("(and {} {domain})", st.path);
        let start = self.failures.len();
        let body = arrow.as_arrow_function().body().ok_or("missing predicate body")?;
        let cond = if map { self.expr(&inner, body)?.js()? } else { self.cond(&inner, body)? };
        for fail in &mut self.failures[start..] {
            *fail = format!("(exists (({i} Int)) {fail})");
        }
        Ok((i, domain, cond))
    }
    fn arbitrary(&mut self, sort: &str) -> String {
        let sym = self.fresh();
        let _ = writeln!(self.script, "(declare-const {sym} {sort})");
        sym
    }
    fn invariants(&mut self, st: &mut State, inv: &[P<Node>], hypothesis: bool) -> Result<()> {
        self.spec = true;
        for &n in inv {
            let goal = self.cond(st, n)?;
            if !hypothesis {
                self.check(st, &goal);
            }
            st.path = self.define("Bool", &format!("(and {} {goal})", st.path));
        }
        self.spec = false;
        Ok(())
    }
    fn havoc(&mut self, st: &mut State, body: P<Node>) {
        st.heap = self.arbitrary("Heap");
        st.sizes = self.arbitrary("Sizes");
        st.order = "unstamped".into();
        st.base_order = self.arbitrary("Order");
        for (name, x) in &mut st.env {
            if assigned(body, name) {
                *x = Term(Ty::Js, self.arbitrary("V"));
                self.assume(&format!("(data {})", x.1));
            } else if matches!(x.0, Ty::Map | Ty::Set | Ty::Array) {
                let size = format!("(select {} {})", st.sizes, x.address());
                self.assume(&format!("(<= 0 {size})"));
                if x.0 == Ty::Array {
                    self.assume(&format!("(<= {size} 4294967295)"));
                } else {
                    self.assume(&format!(
                        "(=> (= {size} 0) (= (select {} {}) ((as const Cells) hole)))",
                        st.heap,
                        x.address()
                    ));
                }
            }
        }
    }
    // forEach snapshots length once but performs HasProperty and Get
    // against the current array at each visited index.
    fn for_each(&mut self, mut st: State, call: P<Node>, inv: &[P<Node>]) -> Result<Vec<State>> {
        if !self.exits.is_empty() || inv.is_empty() {
            return Err("symbolic forEach requires @invariant outside inlined calls".into());
        }
        let c = call.as_call_expression();
        let method = c.expression().as_property_access_expression();
        let r = self.receiver(&st, method.expression(), "index")?;
        let [arrow] = c.arguments().nodes() else {
            return Err("expected one forEach callback".into());
        };
        if r.0 != Ty::Array
            || arrow.kind() != Kind::ArrowFunction
            || arrow.modifiers().is_some()
            || c.question_dot_token().is_some()
            || method.question_dot_token().is_some()
        {
            return Err("expected synchronous array forEach".into());
        }
        let body = arrow.body().ok_or("missing callback body")?;
        if contains_return(body) {
            return Err("early returns in symbolic forEach are unsupported".into());
        }
        let length = st.size(&r);
        if st.env.insert("cursor".into(), Term(Ty::Integer, "0".into())).is_some()
            || st.env.insert("initialLength".into(), Term(Ty::Integer, length.clone())).is_some()
        {
            return Err("reserved forEach invariant names".into());
        }
        self.invariants(&mut st, inv, false)?;
        self.havoc(&mut st, body);
        let i = self.arbitrary("Int");
        st.env.insert("cursor".into(), Term(Ty::Integer, i.clone()));
        st.path = self.define("Bool", &format!("(and {} (<= 0 {i}) (<= {i} {length}))", st.path));
        self.invariants(&mut st, inv, true)?;
        let slot = st.slot(&r, &i);
        let mut active = st.clone();
        let mut skipped = st.clone();
        active.path = self
            .define("Bool", &format!("(and {} (< {i} {length}) (distinct {slot} hole))", st.path));
        skipped.path =
            self.define("Bool", &format!("(and {} (< {i} {length}) (= {slot} hole))", st.path));
        let values = [Term(Ty::Js, slot), Term(Ty::Count, i.clone()), r];
        let mut bound = Vec::new();
        for (index, param) in arrow.parameters().iter().enumerate() {
            let p = param.as_parameter_declaration();
            let id = ident(p.name())?;
            check_binding(&id)?;
            if p.initializer().is_some()
                || p.dot_dot_dot_token().is_some()
                || active
                    .env
                    .insert(
                        id.clone(),
                        values.get(index).ok_or("too many callback parameters")?.clone(),
                    )
                    .is_some()
            {
                return Err("invalid or shadowed forEach parameter".into());
            }
            bound.push(id);
        }
        let mut paths = if body.kind() == Kind::Block {
            self.block(active, body)?
        } else {
            self.effect(&mut active, body)?;
            vec![active]
        };
        paths.push(skipped);
        for mut tail in paths {
            for id in &bound {
                tail.env.remove(id);
            }
            tail.env.insert("cursor".into(), Term(Ty::Integer, format!("(+ {i} 1)")));
            self.invariants(&mut tail, inv, false)?;
        }
        st.path = self.define("Bool", &format!("(and {} (= {i} {length}))", st.path));
        st.env.remove("cursor");
        st.env.remove("initialLength");
        Ok(vec![st])
    }
    // Prove initialisation and preservation from an arbitrary loop head.
    // Replace both stores together so potentially aliased bindings cannot
    // retain stale cells. Only stable references keep their collection kind.
    fn induction(&mut self, mut st: State, n: P<Node>, inv: &[P<Node>]) -> Result<Vec<State>> {
        if !self.exits.is_empty() {
            return Err("inlined loops require an effect summary".into());
        }
        if inv.is_empty() {
            return Err("symbolic while requires @invariant".into());
        }
        let w = n.as_while_statement();
        self.invariants(&mut st, inv, false)?;
        self.havoc(&mut st, w.statement());
        self.invariants(&mut st, inv, true)?;
        let test = self.cond(&st, w.expression())?;
        let mut entered = st.clone();
        entered.path = self.define("Bool", &format!("(and {} {test})", st.path));
        for mut tail in self.statement(entered, w.statement())? {
            self.invariants(&mut tail, inv, false)?;
        }
        st.path = self.define("Bool", &format!("(and {} (not {test}))", st.path));
        Ok(vec![st])
    }
    // Existence of a matching entry is independent of traversal order for a
    // pure search with a constant boolean early return. The predicate is still
    // required to be defined for every candidate (a conservative obligation).
    fn search(&mut self, mut st: State, n: P<Node>) -> Result<Vec<State>> {
        let w = n.as_for_in_or_of_statement();
        let init = w.initializer();
        if w.await_modifier().is_some()
            || init.kind() != Kind::VariableDeclarationList
            || !init.flags().intersects(tsrs_ast::NodeFlags::Let | tsrs_ast::NodeFlags::Const)
        {
            return Err("expected synchronous for-of with a local binding".into());
        }
        let [decl] = init.as_variable_declaration_list().declarations().nodes() else {
            return Err("expected one for-of binding".into());
        };
        let binding = decl.as_variable_declaration().name();
        let r = self.expr(&st, w.expression())?;
        let i = self.fresh();
        let mut inner = st.clone();
        let mut bind = |name: String, v: Term| -> Result<()> {
            check_binding(&name)?;
            if inner.env.insert(name, v).is_some() {
                return Err("shadowed iteration variable".into());
            }
            Ok(())
        };
        let (sort, domain) = match r.0 {
            Ty::Array => {
                bind(ident(binding)?, Term(Ty::Js, format!("(readCell {})", st.slot(&r, &i))))?;
                ("Int", format!("(and (<= 0 {i}) (< {i} {}))", st.size(&r)))
            }
            Ty::Map | Ty::Set => {
                let slot = st.slot(&r, &i);
                let key = Term(Ty::Js, format!("(key {i})"));
                if r.0 == Ty::Set {
                    bind(ident(binding)?, key)?;
                } else {
                    let names = super::array_binding_names(binding)?;
                    let [k, v] = names.as_slice() else {
                        return Err("expected [key, value]".into());
                    };
                    bind(k.clone(), key)?;
                    bind(v.clone(), Term(Ty::Js, slot.clone()))?;
                }
                ("V", format!("(and (data {i}) (distinct {slot} hole))"))
            }
            _ => return Err("expected symbolic collection".into()),
        };
        let test = single(self.file, w.statement())?;
        if test.kind() == Kind::ReturnStatement {
            let _ = writeln!(self.script, "(declare-const {i} {sort})");
            let first = if r.0 == Ty::Array {
                format!("(= {i} 0)")
            } else {
                let other = self.fresh();
                let slot = st.slot(&r, &other);
                let rank = st.rank(&r, &i);
                let next = st.rank(&r, &other);
                format!(
                    "(forall (({other} V)) (=> (and (data {other}) (distinct {slot} hole) (distinct (key {i}) (key {other}))) (< {rank} {next})))"
                )
            };
            inner.path = self.define("Bool", &format!("(and {} {domain} {first})", st.path));
            let value = self.expr(
                &inner,
                test.as_return_statement().expression().ok_or("missing first value")?,
            )?;
            inner.env = st.env.clone();
            self.finish(inner, value)?;
            st.path = self.define("Bool", &format!("(and {} (= {} 0))", st.path, st.size(&r)));
            return Ok(vec![st]);
        }
        if test.kind() != Kind::IfStatement || test.as_if_statement().else_statement().is_some() {
            return Err("for-of expects a pure if search".into());
        }
        let branch = test.as_if_statement();
        let ret = single(self.file, branch.then_statement())?;
        if ret.kind() != Kind::ReturnStatement {
            return Err("search must return a boolean literal".into());
        }
        let value = ret.as_return_statement().expression().ok_or("missing search result")?;
        if !matches!(value.kind(), Kind::TrueKeyword | Kind::FalseKeyword) {
            return Err("search requires a constant boolean result".into());
        }
        inner.path = format!("(and {} {domain})", st.path);
        let start = self.failures.len();
        let cond = self.cond(&inner, branch.expression())?;
        for fail in &mut self.failures[start..] {
            *fail = format!("(exists (({i} {sort})) {fail})");
        }
        let found = self.define("Bool", &format!("(exists (({i} {sort})) (and {domain} {cond}))"));
        let mut early = st.clone();
        early.path = format!("(and {} {found})", st.path);
        self.finish(early, Term(Ty::Bool, (value.kind() == Kind::TrueKeyword).to_string()))?;
        st.path = format!("(and {} (not {found}))", st.path);
        Ok(vec![st])
    }
    fn allocate(&mut self, st: &mut State, ty: Ty, cells: &str, size: &str) -> Term {
        // Arbitrary address disjoint from all live bindings. Unknown cells
        // may still alias it in the abstraction, which only weakens proofs.
        let id = self.arbitrary("Int");
        let v = Term(ty, format!("(obj {id})"));
        let kind = match ty {
            Ty::Array => 1,
            Ty::Map => 2,
            Ty::Record => 4,
            _ => 3,
        };
        self.assume(&format!("(= (kind {id}) {kind})"));
        for x in st.env.values().chain(self.entry.env.values()) {
            if matches!(x.0, Ty::Map | Ty::Set | Ty::Js | Ty::Array | Ty::Record) {
                let _ = writeln!(self.script, "(assert (distinct {} {}))", v.1, x.1);
            }
        }
        self.update(st, &v, cells, size);
        v
    }
    fn update(&mut self, st: &mut State, r: &Term, cells: &str, size: &str) {
        let addr = r.address();
        st.heap = self.define("Heap", &format!("(store {} {addr} {cells})", st.heap));
        st.sizes = self.define("Sizes", &format!("(store {} {addr} {size})", st.sizes));
    }
    fn write_index(
        &mut self,
        st: &mut State,
        target: P<Node>,
        value: Option<P<Node>>,
    ) -> Result<Term> {
        let p = target.as_element_access_expression();
        let r = self.receiver(st, p.expression(), "index")?;
        if r.0 != Ty::Array {
            return Err("indexed writes require an array".into());
        }
        let index = self.expr(st, p.argument_expression())?;
        let i = self.index(st, &index)?;
        let size = st.size(&r);
        let cells = st.cells(&r);
        if let Some(rhs) = value {
            let val = self.expr(st, rhs)?;
            let x = val.js()?;
            // Uninitialised slots beyond length are unconstrained in the input.
            // A sparse extension makes the entire gap absent, even after pop.
            let k = self.fresh();
            let next = format!(
                "(lambda (({k} V)) (ite (= {k} (idx {i})) {x} (ite (and ((_ is idx) {k}) (<= {size} (iv {k})) (< (iv {k}) {i})) hole (select {cells} {k}))))"
            );
            self.update(st, &r, &next, &format!("(ite (< {i} {size}) {size} (+ {i} 1))"));
            Ok(val)
        } else {
            self.update(st, &r, &format!("(store {cells} (idx {i}) hole)"), &size);
            Ok(Term(Ty::Bool, "true".into()))
        }
    }
    fn record_write(
        &mut self,
        st: &mut State,
        target: P<Node>,
        rhs: Option<P<Node>>,
    ) -> Result<Term> {
        let p = target.as_property_access_expression();
        let receiver = self.receiver(st, p.expression(), "field")?;
        if receiver.0 != Ty::Record {
            return Err("expected plain record write".into());
        }
        let key = field(p.name())?;
        // Resolve the location before the RHS, but store into the updated heap.
        let (value, result) = if let Some(rhs) = rhs {
            let v = self.effect(st, rhs)?;
            (v.js()?, v)
        } else {
            ("hole".to_owned(), Term(Ty::Bool, "true".into()))
        };
        let cells = format!("(store {} {key} {value})", st.cells(&receiver));
        self.update(st, &receiver, &cells, &st.size(&receiver));
        Ok(result)
    }
    fn record_literal(&mut self, st: &mut State, n: P<Node>) -> Result<Term> {
        let mut cells = "((as const Cells) hole)".to_owned();
        for &p in n.as_object_literal_expression().properties().nodes() {
            let (name, expr) = match p.kind() {
                Kind::PropertyAssignment => {
                    let prop = p.as_property_assignment();
                    (prop.name(), prop.initializer())
                }
                Kind::ShorthandPropertyAssignment => {
                    let name = p.as_shorthand_property_assignment().name();
                    (name, name)
                }
                _ => return Err("only ordinary record data fields are supported".into()),
            };
            let key = field(name)?;
            let value = self.expr(st, expr)?.js()?;
            cells = self.define("Cells", &format!("(store {cells} {key} {value})"));
        }
        Ok(self.allocate(st, Ty::Record, &cells, "0"))
    }
    // Inline source bodies. A callee has fresh lexical bindings and its own
    // old(...) snapshot, but shares both stores with the caller.
    fn inline(&mut self, caller: &mut State, n: P<Node>) -> Result<Term> {
        let c = n.as_call_expression();
        let name = ident(c.expression())?;
        if caller.env.contains_key(&name)
            || c.question_dot_token().is_some()
            || self.calls.len() >= 8
            || self.calls.contains(&name)
        {
            return Err(format!("recursive, optional or shadowed collection call {name}"));
        }
        let node = *self
            .file
            .statements
            .nodes()
            .iter()
            .find(|f| {
                f.kind() == Kind::FunctionDeclaration
                    && f.name().is_some_and(|id| ident(id).as_ref() == Ok(&name))
            })
            .ok_or("expected a same-file collection function")?;
        let anns = annotations_for_node(self.file, node);
        if !anns.iter().any(|a| a.kind == AnnotationKind::Collections) {
            return Err("callee must use @collections".into());
        }
        let f = node.as_function_declaration();
        let params = f.parameters().ok_or("missing parameters")?.nodes();
        let args = c.arguments().nodes();
        if args.len() != params.len() {
            return Err("collection call arity mismatch".into());
        }
        let mut local = caller.clone();
        local.env.clear();
        for (param, &arg) in params.iter().zip(args) {
            let id = ident(param.as_parameter_declaration().name())?;
            local.env.insert(id, self.expr(caller, arg)?);
        }
        let outer = std::mem::replace(&mut self.entry, local.clone());
        let post = std::mem::take(&mut self.post);
        self.spec = true;
        for a in anns {
            match a.kind {
                AnnotationKind::Requires => {
                    let goal = self.cond(&local, formula(&a.text)?)?;
                    self.check(&local, &goal);
                    local.path = self.define("Bool", &format!("(and {} {goal})", local.path));
                }
                AnnotationKind::Ensures => self.post.push(formula(&a.text)?),
                _ => {}
            }
        }
        self.spec = false;
        self.calls.push(name);
        self.exits.push(Vec::new());
        for exit in self.block(local, f.body().ok_or("callee has no body")?)? {
            self.finish(exit, Term(Ty::Js, "undef".into()))?;
        }
        let mut exits = self.exits.pop().ok_or("missing return frame")?;
        self.calls.pop();
        self.entry = outer;
        self.post = post;
        let (mut joined, mut value) = exits.pop().ok_or("no normal collection return")?;
        for (st, v) in exits {
            let guard = st.path;
            joined.heap =
                self.define("Heap", &format!("(ite {guard} {} {})", st.heap, joined.heap));
            joined.order =
                self.define("Order", &format!("(ite {guard} {} {})", st.order, joined.order));
            joined.sizes =
                self.define("Sizes", &format!("(ite {guard} {} {})", st.sizes, joined.sizes));
            let ty = if value.0 == v.0 && matches!(v.0, Ty::Map | Ty::Array | Ty::Record | Ty::Set)
            {
                v.0
            } else {
                Ty::Js
            };
            value =
                Term(ty, self.define("V", &format!("(ite {guard} {} {})", v.js()?, value.js()?)));
        }
        caller.heap = joined.heap;
        caller.sizes = joined.sizes;
        caller.order = joined.order;
        Ok(value)
    }
    fn effect(&mut self, st: &mut State, n: P<Node>) -> Result<Term> {
        if n.kind() == Kind::CallExpression
            && n.as_call_expression().expression().kind() == Kind::Identifier
        {
            return self.inline(st, n);
        }
        if n.kind() == Kind::ObjectLiteralExpression {
            return self.record_literal(st, n);
        }
        if n.kind() == Kind::ArrayLiteralExpression {
            let items = n.as_array_literal_expression().elements().nodes();
            let mut cells = "((as const Cells) hole)".to_owned();
            for (i, &item) in items.iter().enumerate() {
                if item.kind() != Kind::OmittedExpression {
                    let x = self.expr(st, item)?.js()?;
                    cells = self.define("Cells", &format!("(store {cells} (idx {i}) {x})"));
                }
            }
            return Ok(self.allocate(st, Ty::Array, &cells, &items.len().to_string()));
        }
        if n.kind() == Kind::NewExpression {
            let c = n.as_new_expression();
            let ty = match ident(c.expression())?.as_str() {
                "Map" => Ty::Map,
                "Set" => Ty::Set,
                _ => return Err("expected new Map or Set".into()),
            };
            if c.arguments().is_some_and(|a| !a.nodes().is_empty()) {
                return Err("expected empty collection constructor".into());
            }
            return Ok(self.allocate(st, ty, "((as const Cells) hole)", "0"));
        }
        if n.kind() == Kind::DeleteExpression {
            let p = n.as_delete_expression().expression();
            if p.kind() == Kind::PropertyAccessExpression {
                return self.record_write(st, p, None);
            }
            if p.kind() != Kind::ElementAccessExpression {
                return Err("expected delete array[index]".into());
            }
            return self.write_index(st, p, None);
        }
        if n.kind() == Kind::BinaryExpression
            && n.as_binary_expression().operator_token().kind() == Kind::EqualsToken
        {
            let b = n.as_binary_expression();
            if b.left().kind() == Kind::PropertyAccessExpression {
                return self.record_write(st, b.left(), Some(b.right()));
            }
            if b.left().kind() == Kind::ElementAccessExpression {
                return self.write_index(st, b.left(), Some(b.right()));
            }
            let name = ident(b.left())?;
            let x = self.effect(st, b.right())?;
            if !st.env.contains_key(&name) {
                return Err("unknown assignment target".into());
            }
            st.env.insert(name, x.clone());
            return Ok(x);
        }
        if n.kind() != Kind::CallExpression
            || n.as_call_expression().expression().kind() != Kind::PropertyAccessExpression
        {
            return self.expr(st, n);
        }
        let c = n.as_call_expression();
        let p = c.expression().as_property_access_expression();
        let method = ident(p.name())?;
        if matches!(method.as_str(), "is" | "isNaN") {
            return self.expr(st, n);
        }
        let r = self.receiver(st, p.expression(), &method)?;
        let cells = st.cells(&r);
        let size = st.size(&r);
        let args = c.arguments().nodes();
        match (r.0, method.as_str(), args) {
            (Ty::Array, "map", [arrow]) => {
                let (i, domain, expr) = self.callback(st, &r, *arrow, true)?;
                let k = self.fresh();
                let mapped = format!(
                    "(lambda (({k} V)) (let (({i} (iv {k}))) (ite (and ((_ is idx) {k}) {domain}) {expr} hole)))"
                );
                Ok(self.allocate(st, Ty::Array, &mapped, &size))
            }
            (Ty::Map | Ty::Set, "clear", []) => {
                self.update(st, &r, "((as const Cells) hole)", "0");
                Ok(Term(Ty::Js, "undef".into()))
            }
            (Ty::Map, "set", [_, _])
            | (Ty::Set, "add", [_])
            | (Ty::Set | Ty::Map, "delete", [_]) => {
                let k = self.expr(st, args[0])?.js()?;
                let present = format!("(distinct {} hole)", st.slot(&r, &k));
                if method != "delete" {
                    let addr = r.address();
                    let order = &st.order;
                    let stamp = self.next + 1;
                    st.order=self.define("Order",&format!("(ite {present} {order} (store {order} {addr} (store (select {order} {addr}) (key {k}) {stamp})))"));
                }
                let (val, next, res) = if method == "delete" {
                    (
                        "hole".to_owned(),
                        format!("(ite {present} (- {size} 1) {size})"),
                        Term(Ty::Bool, present),
                    )
                } else {
                    let val = if method == "set" {
                        self.expr(st, args[1])?.js()?
                    } else {
                        "(bit true)".to_owned()
                    };
                    (val, format!("(ite {present} {size} (+ {size} 1))"), r.clone())
                };

                self.update(st, &r, &format!("(store {cells} (key {k}) {val})"), &next);
                Ok(res)
            }
            (Ty::Array, "push", [arg]) => {
                let x = self.expr(st, *arg)?.js()?;
                self.check(st, &format!("(< {size} 4294967295)"));
                let next = format!("(+ {size} 1)");
                self.update(st, &r, &format!("(store {cells} (idx {size}) {x})"), &next);
                Ok(Term(Ty::Count, next))
            }
            (Ty::Array, "pop", []) => {
                let i = format!("(- {size} 1)");
                let value = st.slot(&r, &i);
                self.update(
                    st,
                    &r,
                    &format!("(store {cells} (idx {i}) hole)"),
                    &format!("(ite (= {size} 0) 0 {i})"),
                );
                Ok(Term(Ty::Js, format!("(readCell {value})")))
            }
            _ => self.expr(st, n),
        }
    }
    fn block(&mut self, initial: State, n: P<Node>) -> Result<Vec<State>> {
        let names = initial.env.keys().cloned().collect::<Vec<_>>();
        let mut paths = vec![initial];
        for &stmt in n.as_block().statements().nodes() {
            let mut active = Vec::new();
            for st in paths {
                active.extend(self.statement(st, stmt)?);
            }
            if active.len() > 128 {
                return Err("too many symbolic branches".into());
            }
            paths = active;
        }
        for st in &mut paths {
            st.env.retain(|name, _| names.contains(name));
        }
        Ok(paths)
    }
    fn statement(&mut self, mut st: State, n: P<Node>) -> Result<Vec<State>> {
        self.spend()?;
        let for_each = if n.kind() == Kind::ExpressionStatement {
            let call = n.as_expression_statement().expression();
            (call.kind() == Kind::CallExpression
                && call.as_call_expression().expression().kind() == Kind::PropertyAccessExpression
                && ident(
                    call.as_call_expression().expression().as_property_access_expression().name(),
                )? == "forEach")
                .then_some(call)
        } else {
            None
        };
        let mut inv = Vec::new();
        for ann in annotations_for_node(self.file, n) {
            if ann.kind == AnnotationKind::Invariant
                && (n.kind() == Kind::WhileStatement || for_each.is_some())
            {
                inv.push(formula(&ann.text)?);
                continue;
            }
            if ann.kind != AnnotationKind::Assert {
                return Err("expected @assert or loop @invariant".into());
            }
            self.spec = true;
            let goal = self.cond(&st, formula(&ann.text)?)?;
            self.check(&st, &goal);
            self.spec = false;
        }
        if let Some(call) = for_each {
            return self.for_each(st, call, &inv);
        }
        match n.kind() {
            Kind::ForOfStatement => return self.search(st, n),
            Kind::WhileStatement => return self.induction(st, n, &inv),
            Kind::Block => return self.block(st, n),
            Kind::VariableStatement => {
                let list = n.as_variable_statement().declaration_list();
                if !list.flags().intersects(tsrs_ast::NodeFlags::Let | tsrs_ast::NodeFlags::Const) {
                    return Err("use let or const".into());
                }
                for d in list.as_variable_declaration_list().declarations().nodes() {
                    let decl = d.as_variable_declaration();
                    let name = ident(decl.name())?;
                    check_binding(&name)?;
                    let value =
                        self.effect(&mut st, decl.initializer().ok_or("expected initializer")?)?;
                    if st.env.insert(name, value).is_some() {
                        return Err("shadowed symbolic binding".into());
                    }
                }
            }
            Kind::ExpressionStatement => {
                self.effect(&mut st, n.as_expression_statement().expression())?;
            }
            Kind::IfStatement => {
                let branch = n.as_if_statement();
                let guard = self.cond(&st, branch.expression())?;
                let mut yes = st.clone();
                yes.path = self.define("Bool", &format!("(and {} {guard})", st.path));
                st.path = self.define("Bool", &format!("(and {} (not {guard}))", st.path));
                let mut paths = self.statement(yes, branch.then_statement())?;
                if let Some(other) = branch.else_statement() {
                    paths.extend(self.statement(st, other)?);
                } else {
                    paths.push(st);
                }
                return Ok(paths);
            }
            Kind::ReturnStatement => {
                let value = if let Some(expr) = n.as_return_statement().expression() {
                    self.effect(&mut st, expr)?
                } else {
                    Term(Ty::Js, "undef".into())
                };
                self.finish(st, value)?;
                return Ok(Vec::new());
            }
            _ => return Err(format!("unsupported symbolic statement {:?}", n.kind())),
        }
        Ok(vec![st])
    }
    fn finish(&mut self, mut st: State, value: Term) -> Result<()> {
        if let Some(frame) = self.exits.last_mut() {
            frame.push((st.clone(), value.clone()));
        }
        st.env.insert("result".into(), value);
        self.spec = true;
        for i in 0..self.post.len() {
            let goal = self.cond(&st, self.post[i])?;
            self.check(&st, &goal);
        }
        self.spec = false;
        Ok(())
    }
    fn param(&mut self, n: P<Node>) -> Result<()> {
        let p = n.as_parameter_declaration();
        let name = ident(p.name())?;
        check_binding(&name)?;
        if p.initializer().is_some() {
            return Err("default collection arguments are unsupported".into());
        }
        let node = skip_type_parentheses(p.type_().ok_or("missing type")?);
        let mut ty = shape(node);
        if ty == Ty::Js && node.kind() == Kind::TypeReference {
            let name = ident(node.as_type_reference_node().type_name())?;
            if self.file.statements.nodes().iter().any(|d| {
                d.kind() == Kind::InterfaceDeclaration
                    && d.name().is_some_and(|id| ident(id).as_ref() == Ok(&name))
            }) {
                ty = Ty::Record;
            }
        }
        let sym = self.fresh();
        let _ = writeln!(self.script, "(declare-const {sym} V)");
        self.assume(&format!("(data {sym})"));
        if ty == Ty::Js {
            let tag = match node.kind() {
                Kind::ObjectKeyword => Some("obj"),
                Kind::NumberKeyword => Some("num"),
                Kind::StringKeyword => Some("txt"),
                Kind::BooleanKeyword => Some("bit"),
                _ => None,
            };
            if let Some(t) = tag {
                self.assume(&format!("((_ is {t}) {sym})"));
            }
        } else {
            let k = match ty {
                Ty::Array => 1,
                Ty::Map => 2,
                Ty::Record => 4,
                _ => 3,
            };
            self.assume(&format!("(and ((_ is obj) {sym}) (= (kind (addr {sym})) {k}) (<= 0 (select s0 (addr {sym}))))"));
            if ty == Ty::Array {
                self.assume(&format!("(<= (select s0 (addr {sym})) 4294967295)"));
            } else if ty != Ty::Record {
                self.assume(&format!("(=> (= (select s0 (addr {sym})) 0) (= (select h0 (addr {sym})) ((as const Cells) hole)))"));
            }
        }
        if self.entry.env.insert(name, Term(ty, sym)).is_some() {
            return Err("duplicate symbolic binding".into());
        }
        Ok(())
    }
}

fn single(file: P<SourceFile>, n: P<Node>) -> Result<P<Node>> {
    if !annotations_for_node(file, n).is_empty() {
        return Err("annotation inside symbolic search".into());
    }
    if n.kind() != Kind::Block {
        return Ok(n);
    }
    let [stmt] = n.as_block().statements().nodes() else {
        return Err("expected one search statement".into());
    };
    single(file, *stmt)
}

fn contains_return(n: P<Node>) -> bool {
    n.kind() == Kind::ReturnStatement || n.for_each_child(&mut contains_return)
}
fn assigned(n: P<Node>, name: &str) -> bool {
    if n.kind() == Kind::BinaryExpression
        && n.as_binary_expression().operator_token().kind() == Kind::EqualsToken
        && ident(n.as_binary_expression().left()).as_deref() == Ok(name)
    {
        return true;
    }
    n.for_each_child(&mut |child| assigned(child, name))
}

pub(super) fn lower(node: P<Node>, file: P<SourceFile>, anns: &[Annotation]) -> Result<String> {
    if is_async_function(node) {
        return Err("symbolic collections require synchronous functions".into());
    }
    let f = node.as_function_declaration();
    let mut b = Builder {
        file,
        script: PRELUDE.into(),
        next: 0,
        failures: Vec::new(),
        entry: State {
            binder_depth: 0,
            env: BTreeMap::new(),
            heap: "h0".into(),
            sizes: "s0".into(),
            order: "unstamped".into(),
            base_order: "order0".into(),
            path: "true".into(),
        },
        post: Vec::new(),
        calls: vec![ident(f.name().ok_or("missing function name")?)?],
        exits: Vec::new(),
        spec: true,
        fuel: 20000,
    };
    for &p in f.parameters().ok_or("missing parameters")?.nodes() {
        b.param(p)?;
    }
    let mut st = b.entry.clone();
    for a in anns {
        match a.kind {
            AnnotationKind::Requires => {
                let cond = b.cond(&st, formula(&a.text)?)?;
                st.path = b.define("Bool", &format!("(and {} {cond})", st.path));
            }
            AnnotationKind::Ensures => b.post.push(formula(&a.text)?),
            _ => {}
        }
    }
    if b.post.is_empty() {
        return Err("@collections requires an @ensures clause".into());
    }
    b.spec = false;
    for exit in b.block(st, f.body().ok_or("expected function body")?)? {
        b.finish(exit, Term(Ty::Js, "undef".into()))?;
    }
    let _ = writeln!(
        b.script,
        "(assert (or {}))\n(check-sat-using (then simplify solve-eqs elim-term-ite simplify smt))",
        b.failures.join(" ")
    );
    Ok(b.script)
}
