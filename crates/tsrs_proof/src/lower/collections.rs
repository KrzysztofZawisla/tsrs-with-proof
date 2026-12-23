//! SMT model for open inputs. All references address the same heap.
//! Generated variables are independent of source identifiers.
mod chain;
mod completion;
mod external;
mod frame;
mod generated;
mod infer;
mod objects;
mod proxy;
mod schedule;
use super::{
    Annotation, AnnotationKind, ExternalModuleIndicatorOptions, Kind, Node, P, Path, ScriptKind,
    SourceFile, SourceFileParseOptions, Type, annotations_for_node, is_async_function,
    parse_source_file, skip_type_parentheses, string_literal_value,
};
use crate::smt::Binary64;
use std::collections::BTreeMap;
use std::fmt::Write as _;

type Result<T> = std::result::Result<T, String>;

const PRELUDE: &str = r"
(set-option :timeout 8000)
(set-option :produce-models false)
(set-logic ALL)
(define-sort F () (_ FloatingPoint 11 53))
(declare-datatypes () ((V undef nil hole (num (fpv F)) (bit (bv Bool)) (txt (sv String)) (sym (sid Int)) (registered (registry String)) (wellKnown (wellKnownId String)) (obj (addr Int)) (idx (iv Int)) (opaque (tag Int)))))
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
(declare-const objectProto Int)
(assert (= (kind objectProto) 11))
(define-sort Links () (Array Int V))
(declare-const links0 Links)
(declare-fun height (Links V) Int)
(declare-fun reaches (Links V V) Bool)
(declare-fun inherited (Heap Links V V) V)
(define-fun protoNode ((x V)) Bool
  (and ((_ is obj) x) (or (= (addr x) objectProto) (= (kind (addr x)) 4) (= (kind (addr x)) 12))))
(define-fun parentOf ((links Links) (x V)) V
  (ite (= (addr x) objectProto) nil (ite (= (kind (addr x)) 4) (obj objectProto) (select links (addr x)))))
(define-fun symbolKey ((x V)) Bool (or ((_ is sym) x) ((_ is registered) x) ((_ is wellKnown) x)))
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
    Predecessor,
    Binding,
    Proxy,
    Handle,
    Revoker,
    TypeError,
    Dynamic,
    Intrinsic,
    External,
    Opaque,
    ForeignAccessor,
    Callable,
    Key,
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
#[derive(Clone, Debug, PartialEq, Eq)]
struct Term(Ty, String);
impl Term {
    fn js(&self) -> Result<String> {
        Ok(match self.0 {
            Ty::Binding | Ty::Predecessor => return Err("unresolved lexical location".into()),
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
    // Captures hold lexical locations. Values belong to the path, including
    // abrupt completions, and survive restoring the caller's environment.
    lexical: BTreeMap<String, Term>,
    shapes: BTreeMap<String, objects::Shape>,
    binder_depth: usize,
    env: BTreeMap<String, Term>,
    heap: String,
    links: String,
    sizes: String,
    order: String,
    base_order: String,
    path: String,
}
impl State {
    fn binding(&self, name: &str) -> Option<&Term> {
        let term = self.env.get(name)?;
        if term.0 == Ty::Binding { self.lexical.get(&term.1) } else { Some(term) }
    }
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

struct Iteration {
    callback: bool,
    receiver: Term,
    last: Option<String>,
    breaks: Vec<State>,
    continues: Vec<State>,
}
pub(super) type Sources = BTreeMap<String, (P<SourceFile>, P<Node>)>;
struct Builder {
    infer_heap: bool,
    total_queue: Option<String>,
    async_root: bool,
    frame: frame::Frame,
    // Candidates are hints only. Calling through a symbolic field always
    // requires an SMT proof of the loaded function's identity.
    field_candidates: BTreeMap<(String, String), usize>,
    loaded_candidates: BTreeMap<String, usize>,
    opaque_code: std::collections::BTreeSet<String>,
    opaque_functions: Vec<P<Node>>,
    eval_cells: std::collections::BTreeSet<String>,
    compiled: Vec<generated::Body>,
    sources: BTreeMap<String, String>,
    chains: BTreeMap<usize, chain::Chain>,
    induction: Option<chain::Hypothesis>,
    imports: Sources,
    root_file: P<SourceFile>,
    effects: BTreeMap<(String, String), external::Effect>,
    proxies: BTreeMap<String, proxy::Proxy>,
    active_traps: Vec<(String, P<Node>)>,
    trap_rank: Option<String>,
    fresh: Vec<Vec<objects::Fresh>>,
    method_bound: usize,
    trap_layouts: Vec<(String, P<Node>, BTreeMap<String, objects::Shape>)>,
    methods: Vec<objects::Method>,
    scope: Vec<P<Node>>,
    iterations: Vec<Iteration>,
    handles: BTreeMap<String, (Term, Term)>,
    revokers: BTreeMap<String, Term>,
    symbols: Vec<(String, String)>,
    allocation_paths: BTreeMap<String, String>,
    errors: Vec<(State, Term)>,
    returns: Vec<(State, Term)>,
    defer: Option<usize>,
    file: P<SourceFile>,
    script: String,
    next: usize,
    failures: Vec<String>,
    root_posts: std::collections::BTreeSet<usize>,
    entry: State,
    post: Vec<P<Node>>,
    calls: Vec<String>,
    rank: Option<String>,
    pending: Vec<P<Node>>,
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
    let mut expr = stmt.as_expression_statement().expression();
    while expr.kind() == Kind::ParenthesizedExpression {
        expr = expr.as_parenthesized_expression().expression();
    }
    Ok(expr)
}
fn check_binding(name: &str) -> Result<()> {
    if matches!(
        name,
        "exception"
            | "TypeError"
            | "Symbol"
            | "eval"
            | "Function"
            | "Proxy"
            | "Reflect"
            | "undefined"
            | "NaN"
            | "Infinity"
            | "result"
            | "Object"
            | "Number"
            | "Map"
            | "Set"
            | "Array"
    ) {
        return Err(format!("reserved collection binding {name}"));
    }
    Ok(())
}
impl Builder {
    // Only generated SMT terms enter a relational observation. These comments
    // are ignored by ordinary verification and never accepted from serialized IR.
    fn observe(&mut self, st: &State, kind: &str, value: &str) {
        if !crate::smt::recording() {
            return;
        }
        let snapshot =
            [kind, &st.path, value, &st.heap, &st.sizes, &st.links, &st.order, &st.base_order];
        let encoded = serde_json::to_string(&snapshot).expect("serializable observation");
        let _ = writeln!(self.script, ";@observe {encoded}");
        self.observe_handlers(st);
    }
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
                        .binding(&name)
                        .cloned()
                        .ok_or_else(|| format!("unknown collection name {name}")),
                }
            }
            Kind::ThisKeyword => st.env.get("this").cloned().ok_or_else(|| "unbound this".into()),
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
                if ident(p.expression()).as_deref() == Ok("Symbol")
                    && matches!(
                        name.as_str(),
                        "iterator"
                            | "asyncIterator"
                            | "hasInstance"
                            | "isConcatSpreadable"
                            | "match"
                            | "matchAll"
                            | "replace"
                            | "search"
                            | "species"
                            | "split"
                            | "toPrimitive"
                            | "toStringTag"
                            | "unscopables"
                    )
                {
                    return Ok(Term(Ty::Js, format!(r#"(wellKnown "{name}")"#)));
                }
                if name == "prototype" && ident(p.expression()).as_deref() == Ok("Object") {
                    return Ok(Term(Ty::Intrinsic, "(obj objectProto)".into()));
                }
                let op = if matches!(name.as_str(), "length" | "size") {
                    name.as_str()
                } else {
                    "field"
                };
                let x = self.receiver(st, p.expression(), op)?;
                if !self.spec && self.frame.restricts_reads() {
                    if x.0 == Ty::Record {
                        self.access_frame(st, &x, &field(p.name())?, false);
                    } else {
                        self.access_frame(st, &x, "", false);
                    }
                }
                match (x.0, ident(p.name())?.as_str()) {
                    (Ty::Handle, key) => self.handle_part(&x, key),
                    (Ty::External, _) => Ok(Term(
                        Ty::Js,
                        format!(
                            "(readCell {})",
                            self.external_cell(st, &x, &field(p.name())?, false)?
                        ),
                    )),
                    (Ty::Dynamic, _) if self.spec => self.method_value(st, &x, &field(p.name())?),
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
                if x.0 == Ty::External {
                    let k = self.property_key(st, a.argument_expression())?;
                    return Ok(Term(
                        Ty::Js,
                        format!("(readCell {})", self.external_cell(st, &x, &k.1, false)?),
                    ));
                }
                if x.0 == Ty::Record {
                    let k = self.property_key(st, a.argument_expression())?;
                    self.access_frame(st, &x, &k.1, false);
                    return Ok(Term(
                        Ty::Js,
                        format!("(readCell (select {} {}))", st.cells(&x), k.1),
                    ));
                }
                if x.0 != Ty::Array {
                    return Err("indexing requires an array".into());
                }
                let value = self.expr(st, a.argument_expression())?;
                let i = self.index(st, &value)?;
                self.access_frame(st, &x, &format!("(idx {i})"), false);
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
        use Kind::{AmpersandAmpersandToken as And, BarBarToken as Or};
        let expr = n.as_binary_expression();
        let op = expr.operator_token().kind();
        let left = self.expr(st, expr.left())?;
        if op == Kind::InstanceOfKeyword && ident(expr.right()).as_deref() == Ok("TypeError") {
            let x = left.js()?;
            // A proxy can intercept the prototype walk.
            self.check(st, &format!("(not (and ((_ is obj) {x}) (= (kind (addr {x})) 5)))"));
            return Ok(Term(Ty::Bool, format!("(and ((_ is obj) {x}) (= (kind (addr {x})) 9))")));
        }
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
        self.combine(st, op, &left, &right)
    }
    fn combine(&mut self, st: &State, op: Kind, left: &Term, right: &Term) -> Result<Term> {
        use Kind::{
            AsteriskToken as Mul, EqualsEqualsEqualsToken as Eq, EqualsEqualsToken as LooseEq,
            ExclamationEqualsEqualsToken as Ne, ExclamationEqualsToken as LooseNe,
            GreaterThanEqualsToken as Ge, GreaterThanToken as Gt, LessThanEqualsToken as Le,
            LessThanToken as Lt, MinusToken as Sub, PlusToken as Add, SlashToken as Div,
        };
        if left.0 == Ty::Bool && right.0 == Ty::Bool && matches!(op, Eq | Ne | LooseEq | LooseNe) {
            let oper = if matches!(op, Eq | LooseEq) { "=" } else { "distinct" };
            return Ok(Term(Ty::Bool, format!("({oper} {} {})", left.1, right.1)));
        }
        let integer = |t: &Term| matches!(t.0, Ty::Integer | Ty::Literal | Ty::Count);
        if integer(left)
            && integer(right)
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
        if op == Kind::InKeyword && right.0 == Ty::External {
            let k = left.js()?;
            self.check(st, &Self::data_key(&k));
            let slot = self.external_cell(st, right, &k, false)?;
            return Ok(Term(Ty::Bool, format!("(distinct {slot} hole)")));
        }
        if op == Kind::InKeyword && right.0 == Ty::Array {
            let i = self.index(st, left)?;
            self.access_frame(st, right, &format!("(idx {i})"), false);
            return Ok(Term(Ty::Bool, format!("(distinct {} hole)", st.slot(right, &i))));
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
            Lt => Binary64::Lt,
            Le => Binary64::Le,
            Gt => Binary64::Gt,
            Ge => Binary64::Ge,
            Add => Binary64::Add,
            Sub => Binary64::Sub,
            Mul => Binary64::Mul,
            Div => Binary64::Div,
            _ => return Err(format!("unsupported symbolic operator {op:?}")),
        };
        self.check(st, &format!("(and ((_ is num) {a}) ((_ is num) {b}))"));
        let value = oper.apply(&format!("(fpv {a})"), &format!("(fpv {b})"));
        if matches!(op, Add | Sub | Mul | Div) {
            Ok(Term(Ty::Js, format!("(num {value})")))
        } else {
            Ok(Term(Ty::Bool, value))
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
                ("separated", [_, _, ..]) | ("reachable", [_, _]) => {
                    let roots = args
                        .iter()
                        .map(|&arg| self.expr(st, arg)?.js())
                        .collect::<Result<Vec<_>>>()?;
                    let objects = roots
                        .iter()
                        .map(|r| format!("((_ is obj) {r})"))
                        .collect::<Vec<_>>()
                        .join(" ");
                    // A nonzero color is closed under data edges and live Map/Set keys.
                    // A path exists iff no such closed region separates start from end.
                    let heap = &st.heap;
                    let closure = format!(
                        "(forall ((owner Int)(slot V)) (let ((cell (select (select {heap} owner) slot))(side (select region owner))) (=> (and (distinct side 0) (distinct cell hole)) (and (=> ((_ is obj) cell) (= (select region (addr cell)) side)) (=> (and (or (= (kind owner) 2) (= (kind owner) 3)) ((_ is obj) slot)) (= (select region (addr slot)) side))))))"
                    );
                    let colors = roots
                        .iter()
                        .enumerate()
                        .map(|(i, r)| {
                            let color = if name == "reachable" && i == 1 { 0 } else { i + 1 };
                            format!("(= (select region (addr {r})) {color})")
                        })
                        .collect::<Vec<_>>()
                        .join(" ");
                    let partition =
                        format!("(exists ((region (Array Int Int))) (and {colors} {closure}))");
                    let pred = if name == "reachable" {
                        format!("(and {objects} (not {partition}))")
                    } else {
                        format!("(and {objects} (distinct {}) {partition})", roots.join(" "))
                    };
                    return Ok(Term(Ty::Bool, pred));
                }
                ("isExternalHandler" | "isExternalObject", [arg]) => {
                    let x = self.expr(st, *arg)?.js()?;
                    return Ok(Term(Ty::Bool, format!("((_ is obj) {x})")));
                }
                ("isExternalAccessor", [arg]) => {
                    let x = self.expr(st, *arg)?.js()?;
                    return Ok(Term(
                        Ty::Bool,
                        format!("(and ((_ is obj) {x}) (= (kind (addr {x})) 6))"),
                    ));
                }
                ("isMutablePrototypeNode", [arg]) => {
                    let x = self.expr(st, *arg)?.js()?;
                    return Ok(Term(
                        Ty::Bool,
                        format!("(and ((_ is obj) {x}) (= (kind (addr {x})) 12))"),
                    ));
                }
                ("onPrototypeChain", [start, needle]) => {
                    let node = self.expr(st, *start)?;
                    let target = self.expr(st, *needle)?;
                    return Ok(Term(Ty::Bool, self.reachable(st, &node, &target)?));
                }
                ("isPrototypeNode", [arg]) => {
                    return Ok(Term(
                        Ty::Bool,
                        format!("(protoNode {})", self.expr(st, *arg)?.js()?),
                    ));
                }
                ("prototypeOf", [arg]) => {
                    let r = self.expr(st, *arg)?;
                    return self.parent_of(st, &r);
                }
                ("externalReadsOnly" | "externalWrites" | "externalStores", args) => {
                    return self.verify_frame(st, &name, args);
                }
                ("isIdentifierKey", [arg]) => {
                    let key = self.expr(st, *arg)?.js()?;
                    return Ok(Term(Ty::Bool, Self::identifier_key(&key)));
                }
                ("functionSource", [arg, body]) => {
                    let value = self.expr(st, *arg)?.js()?;
                    let source =
                        string_literal_value(*body).ok_or("expected a literal source witness")?;
                    let literal = proxy::text_key(&source);
                    self.sources.insert(value.clone(), source);
                    return Ok(Term(Ty::Bool, format!("(= {value} {literal})")));
                }
                ("handlerField" | "hasHandlerField", [h, k]) => {
                    let obj = self.expr(st, *h)?;
                    let key = self.property_key(st, *k)?;
                    return self.handler_field(st, &obj, &key.1, name == "hasHandlerField");
                }
                ("trapCapture", [h, key, name]) => {
                    let handler = self.expr(st, *h)?;
                    let key = self.property_key(st, *key)?.1;
                    let name =
                        string_literal_value(*name).ok_or("expected literal capture name")?;
                    return self.trap_capture(st, &handler, &key, &name);
                }
                ("freshTrap", args) => return self.fresh_trap(st, args),
                ("trapIs", args) => return self.trap_is(st, args),
                ("visited", [arg]) => {
                    let key = self.expr(st, *arg)?.js()?;
                    let it = self.iterations.last().ok_or("visited outside traversal")?;
                    if it.receiver.0 == Ty::Array {
                        return Err("use cursor for array iteration".into());
                    }
                    let seen = it.last.as_ref().map_or_else(
                        || "false".into(),
                        |pos| {
                            format!(
                                "(and (distinct {} hole) (<= {} {pos}))",
                                st.slot(&it.receiver, &key),
                                st.rank(&it.receiver, &key)
                            )
                        },
                    );
                    return Ok(Term(Ty::Bool, seen));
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
                ("isSymbol", [arg]) => {
                    return Ok(Term(
                        Ty::Bool,
                        format!("(symbolKey {})", self.expr(st, *arg)?.js()?),
                    ));
                }
                ("isRevoked", [arg]) => {
                    let p = self.expr(st, *arg)?;
                    return self.revoked(st, &p);
                }
                ("isDataKey", [arg]) => {
                    return Ok(Term(Ty::Bool, Self::data_key(&self.expr(st, *arg)?.js()?)));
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
                ("Symbol", "for", [_]) => return self.symbol_new(st, args, true),
                ("Reflect", "get" | "has", [a, b]) => {
                    let r = self.expr(st, *a)?;
                    let key = self.property_key(st, *b)?;
                    let cell = self.external_cell(st, &r, &key.1, false)?;
                    return Ok(if method == "get" {
                        Term(Ty::Js, format!("(readCell {cell})"))
                    } else {
                        Term(Ty::Bool, format!("(distinct {cell} hole)"))
                    });
                }
                ("Object", "hasOwn", [a, b]) => {
                    let r = self.expr(st, *a)?;
                    let k = self.property_key(st, *b)?;
                    let slot = self.external_cell(st, &r, &k.1, true)?;
                    return Ok(Term(Ty::Bool, format!("(distinct {slot} hole)")));
                }
                ("Object" | "Reflect", "getPrototypeOf", [a]) => {
                    let r = self.expr(st, *a)?;
                    return self.parent_of(st, &r);
                }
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
        self.access_frame(st, &r, "", false);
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
    fn capturable(&self, name: &str, v: &Term) -> bool {
        v.0 == Ty::Binding
            || (!matches!(v.0, Ty::Integer | Ty::Bound)
                && !self.file.statements.nodes().iter().any(|&stmt| assigned(stmt, name)))
    }
    fn forget_bindings(&mut self, st: &mut State) {
        for value in st.lexical.values_mut() {
            *value = Term(Ty::Js, self.arbitrary("V"));
            self.assume(&format!("(data {})", value.1));
        }
    }
    fn forget_heap(&mut self, st: &mut State) {
        self.forget_bindings(st);
        st.shapes.clear();
        st.links = self.arbitrary("Links");
        st.heap = self.arbitrary("Heap");
        st.sizes = self.arbitrary("Sizes");
        st.order = "unstamped".into();
        st.base_order = self.arbitrary("Order");
    }
    fn havoc(&mut self, st: &mut State, body: P<Node>) {
        self.forget_heap(st);
        for (name, x) in &mut st.env {
            if x.0 != Ty::Binding && assigned(body, name) {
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
    // Induction over the native iterator cursor. Collection entries are
    // selected in their current order, never copied into a snapshot.
    fn traverse(&mut self, mut st: State, n: P<Node>, inv: &[P<Node>]) -> Result<Vec<State>> {
        if !self.exits.is_empty() || inv.is_empty() {
            return Err("symbolic traversal needs @invariant outside inlined calls".into());
        }
        let callback = n.kind() == Kind::CallExpression;
        let (r, body, names) = if callback {
            let c = n.as_call_expression();
            let method = c.expression().as_property_access_expression();
            let r = self.expr(&st, method.expression())?;
            let [arrow] = c.arguments().nodes() else {
                return Err("expected one forEach callback".into());
            };
            if arrow.kind() != Kind::ArrowFunction
                || arrow.modifiers().is_some()
                || c.question_dot_token().is_some()
                || method.question_dot_token().is_some()
            {
                return Err("expected synchronous forEach".into());
            }
            let mut names = Vec::new();
            for p in arrow.parameters() {
                let p = p.as_parameter_declaration();
                if p.initializer().is_some() || p.dot_dot_dot_token().is_some() {
                    return Err("unsupported callback binding".into());
                }
                names.push(ident(p.name())?);
            }
            (r, arrow.body().ok_or("missing callback body")?, names)
        } else {
            let w = n.as_for_in_or_of_statement();
            let init = w.initializer();
            if w.await_modifier().is_some()
                || init.kind() != Kind::VariableDeclarationList
                || !init.flags().intersects(tsrs_ast::NodeFlags::Let | tsrs_ast::NodeFlags::Const)
            {
                return Err("expected local for-of binding".into());
            }
            let [decl] = init.as_variable_declaration_list().declarations().nodes() else {
                return Err("expected single for-of binding".into());
            };
            let binding = decl.as_variable_declaration().name();
            let r = self.expr(&st, w.expression())?;
            let names = if r.0 == Ty::Map {
                super::array_binding_names(binding)?
            } else {
                vec![ident(binding)?]
            };
            (r, w.statement(), names)
        };
        let array = r.0 == Ty::Array;
        if !matches!(r.0, Ty::Map | Ty::Set | Ty::Array) {
            return Err("expected array, Map or Set".into());
        }
        let original = st.env.clone();
        let nested_array = array && self.iterations.iter().any(|it| it.receiver.0 == Ty::Array);
        if nested_array {
            st.env.remove("cursor");
            st.env.remove("initialLength");
        }
        let length = st.size(&r);
        if array
            && (st.env.insert("cursor".into(), Term(Ty::Integer, "0".into())).is_some()
                || st
                    .env
                    .insert("initialLength".into(), Term(Ty::Integer, length.clone()))
                    .is_some())
        {
            return Err("reserved traversal names".into());
        }
        self.iterations.push(Iteration {
            callback,
            receiver: r.clone(),
            last: None,
            breaks: Vec::new(),
            continues: Vec::new(),
        });
        self.invariants(&mut st, inv, false)?;
        self.havoc(&mut st, body);
        let i = self.arbitrary("Int");
        if array {
            st.env.insert("cursor".into(), Term(Ty::Integer, i.clone()));
            let max = if callback { length.as_str() } else { "4294967295" };
            st.path = self.define("Bool", &format!("(and {} (<= 0 {i}) (<= {i} {max}))", st.path));
        } else {
            self.iterations.last_mut().unwrap().last = Some(i.clone());
        }
        self.invariants(&mut st, inv, true)?;
        let mut active = st.clone();
        let mut tails = Vec::new();
        let (values, done, next) = if array {
            let limit = if callback { length } else { st.size(&r) };
            let slot = st.slot(&r, &i);
            active.path = self.define("Bool", &format!("(and {} (< {i} {limit}))", st.path));
            if callback {
                let mut skipped = active.clone();
                skipped.path =
                    self.define("Bool", &format!("(and {} (= {slot} hole))", active.path));
                tails.push(skipped);
                active.path =
                    self.define("Bool", &format!("(and {} (distinct {slot} hole))", active.path));
            }
            (
                vec![Term(Ty::Js, format!("(readCell {slot})")), Term(Ty::Count, i.clone()), r],
                format!("(>= {i} {limit})"),
                format!("(+ {i} 1)"),
            )
        } else {
            let key = self.arbitrary("V");
            let other = self.fresh();
            let slot = st.slot(&r, &key);
            let rank = st.rank(&r, &key);
            let alternative = st.rank(&r, &other);
            let remaining = format!(
                "(and (data {other}) (distinct {} hole) (> {alternative} {i}))",
                st.slot(&r, &other)
            );
            let earliest = format!(
                "(forall (({other} V)) (=> (and {remaining} (distinct (key {key}) (key {other}))) (< {rank} {alternative})))"
            );
            active.path = self.define(
                "Bool",
                &format!(
                    "(and {} (data {key}) (distinct {slot} hole) (> {rank} {i}) {earliest})",
                    st.path
                ),
            );
            let k = Term(Ty::Js, format!("(key {key})"));
            let v = if r.0 == Ty::Map { Term(Ty::Js, slot) } else { k.clone() };
            let args = if callback { vec![v, k, r] } else { vec![k, v] };
            (args, format!("(forall (({other} V)) (not {remaining}))"), rank)
        };
        if names.len() > values.len() {
            return Err("too many iteration bindings".into());
        }
        for (name, value) in names.into_iter().zip(values) {
            check_binding(&name)?;
            if active.env.insert(name, value).is_some() {
                return Err("shadowed iteration binding".into());
            }
        }
        if callback && body.kind() != Kind::Block {
            self.effect(&mut active, body)?;
            tails.push(active);
        } else {
            tails.extend(self.statement(active, body)?);
        }
        let frame = self.iterations.last_mut().unwrap();
        frame.last = Some(next.clone());
        tails.append(&mut frame.continues);
        for mut tail in tails {
            // A nested induction can rebase all live keys. The outer
            // selected rank is nonpositive and unconstrained in spacing,
            // so any finite insertion history fits around that cursor.
            tail.env.retain(|id, _| st.env.contains_key(id));
            if array {
                tail.env.insert("initialLength".into(), st.env["initialLength"].clone());
                tail.env.insert("cursor".into(), Term(Ty::Integer, next.clone()));
            }
            self.invariants(&mut tail, inv, false)?;
        }
        let mut paths = self.iterations.pop().unwrap().breaks;
        st.path = self.define("Bool", &format!("(and {} {done})", st.path));
        paths.push(st);
        for tail in &mut paths {
            tail.env.retain(|id, _| original.contains_key(id));
            if nested_array {
                for n in ["cursor", "initialLength"] {
                    tail.env.insert(n.into(), original[n].clone());
                }
            }
        }
        Ok(paths)
    }
    // Prove initialisation and preservation from an arbitrary loop head.
    // Replace both stores together so potentially aliased bindings cannot
    // retain stale cells. Only stable references keep their collection kind.
    fn induction(&mut self, mut st: State, n: P<Node>, inv: &[P<Node>]) -> Result<Vec<State>> {
        if !self.exits.is_empty() || !self.iterations.is_empty() {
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
        let rank = if self.infer_heap
            && let Some(base) = infer::pop_target(w.statement())
        {
            let text = format!("{base}.length");
            let before = self.measure(&entered, &text)?;
            let _ = writeln!(self.script, ";@inferred loop @decreases {text}");
            Some((text, before))
        } else {
            None
        };
        for mut tail in self.statement(entered, w.statement())? {
            if let Some((text, before)) = &rank {
                let after = self.measure(&tail, text)?;
                self.check(&tail, &format!("(< {after} {before})"));
            }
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
        let _ = writeln!(self.script, ";@couple {id} allocation {ty:?}");
        if crate::smt::recording() {
            self.script.push_str(";@fresh\n");
        }
        let v = Term(ty, format!("(obj {id})"));
        if crate::smt::recording() {
            self.allocation_paths.insert(v.1.clone(), st.path.clone());
        }
        let kind = match ty {
            Ty::Proxy => 5,
            Ty::Callable => 6,
            Ty::Handle => 7,
            Ty::Revoker => 8,
            Ty::TypeError => 9,
            Ty::Dynamic => 10,
            Ty::Intrinsic => 11,
            Ty::Array => 1,
            Ty::Map => 2,
            Ty::Record => 4,
            _ => 3,
        };
        self.assume(&format!("(= (kind {id}) {kind})"));
        if ty == Ty::Callable {
            for method in &self.methods {
                let _ = writeln!(self.script, "(assert (distinct {} {}))", v.1, method.value.1);
            }
        }
        if ty == Ty::Dynamic {
            for addr in st.shapes.keys() {
                self.assume(&format!("(distinct {} {addr})", v.1));
            }
        }
        for x in st.env.values().chain(self.entry.env.values()) {
            if matches!(
                x.0,
                Ty::Dynamic
                    | Ty::Opaque
                    | Ty::ForeignAccessor
                    | Ty::External
                    | Ty::Intrinsic
                    | Ty::TypeError
                    | Ty::Handle
                    | Ty::Revoker
                    | Ty::Proxy
                    | Ty::Callable
                    | Ty::Map
                    | Ty::Set
                    | Ty::Js
                    | Ty::Array
                    | Ty::Record
            ) {
                let _ = writeln!(self.script, "(assert (distinct {} {}))", v.1, x.1);
            }
        }
        if crate::smt::recording() {
            self.script.push_str(";@endFresh\n");
        }
        self.update(st, &v, cells, size);
        v
    }
    fn update(&mut self, st: &mut State, r: &Term, cells: &str, size: &str) {
        let addr = r.address();
        st.heap = self.define("Heap", &format!("(store {} {addr} {cells})", st.heap));
        st.sizes = self.define("Sizes", &format!("(store {} {addr} {size})", st.sizes));
    }
    fn edge_hint(&mut self, receiver: &Term, key: &str, value: &str) {
        if crate::smt::recording() && self.allocation_paths.contains_key(&receiver.1) {
            let triple =
                serde_json::to_string(&[receiver.1.as_str(), key, value]).expect("heap edge");
            let _ = writeln!(self.script, ";@edge {triple}");
        }
    }
    fn write_index(
        &mut self,
        st: &mut State,
        target: P<Node>,
        value: Option<P<Node>>,
    ) -> Result<Term> {
        let p = target.as_element_access_expression();
        let r = self.receiver(st, p.expression(), "index")?;
        if r.0 == Ty::Record {
            let k = self.property_key(st, p.argument_expression())?;
            self.access_frame(st, &r, &k.1, true);
            let (v, out) = if let Some(rhs) = value {
                let x = self.effect(st, rhs)?;
                (x.js()?, x)
            } else {
                ("hole".into(), Term(Ty::Bool, "true".into()))
            };
            self.edge_hint(&r, &k.1, &v);
            self.update(st, &r, &format!("(store {} {} {v})", st.cells(&r), k.1), &st.size(&r));
            return Ok(out);
        }
        if r.0 != Ty::Array {
            return Err("indexed writes require an array".into());
        }
        let index = self.expr(st, p.argument_expression())?;
        let i = self.index(st, &index)?;
        self.access_frame(st, &r, &format!("(idx {i})"), true);
        let size = st.size(&r);
        if value.is_some() && self.frame.active() {
            let mut grows = st.clone();
            grows.path = format!("(and {} (>= {i} {size}))", st.path);
            self.access_frame(&grows, &r, "", true);
        }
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
        if ident(p.name())? == "length" {
            let r = self.expr(st, p.expression())?;
            if r.0 == Ty::Array {
                self.access_frame(st, &r, "", true);
                let v = self.expr(st, rhs.ok_or("array length is not configurable")?)?;
                let size = match v.0 {
                    Ty::Count | Ty::Literal => v.1.clone(),
                    _ => {
                        let x = v.js()?;
                        self.check(st, &format!("(or (legal {x}) (eq {x} (number 4294967295)))"));
                        format!("(index {x})")
                    }
                };
                self.check(st, &format!("(and (<= 0 {size}) (<= {size} 4294967295))"));
                let k = self.fresh();
                let cells = format!(
                    "(lambda (({k} V)) (ite (and ((_ is idx) {k}) (< (iv {k}) {}) (< (iv {k}) {size})) (select {} {k}) hole))",
                    st.size(&r),
                    st.cells(&r)
                );
                self.update(st, &r, &cells, &size);
                return Ok(v);
            }
        }
        let receiver = self.receiver(st, p.expression(), "field")?;
        if receiver.0 != Ty::Record {
            return Err("expected plain record write".into());
        }
        let key = field(p.name())?;
        self.access_frame(st, &receiver, &key, true);
        // Resolve the location before the RHS, but store into the updated heap.
        let (value, result) = if let Some(rhs) = rhs {
            let v = self.effect(st, rhs)?;
            (v.js()?, v)
        } else {
            ("hole".to_owned(), Term(Ty::Bool, "true".into()))
        };
        self.edge_hint(&receiver, &key, &value);
        let cells = format!("(store {} {key} {value})", st.cells(&receiver));
        self.update(st, &receiver, &cells, &st.size(&receiver));
        Ok(result)
    }
    fn record_literal(&mut self, st: &mut State, n: P<Node>) -> Result<Term> {
        if n.as_object_literal_expression().properties().nodes().iter().any(|&p| {
            matches!(p.kind(), Kind::GetAccessor | Kind::SetAccessor | Kind::MethodDeclaration)
                || p.name().is_some_and(|id| ident(id).as_deref() == Ok("__proto__"))
                || (p.kind() == Kind::PropertyAssignment
                    && matches!(
                        p.as_property_assignment().initializer().kind(),
                        Kind::ArrowFunction | Kind::FunctionExpression
                    ))
        }) {
            return self.dynamic_literal(st, n);
        }
        let mut edges = Vec::new();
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
            if crate::smt::recording() && value.starts_with("(obj ") {
                edges.push((key, value));
            }
        }
        let obj = self.allocate(st, Ty::Record, &cells, "0");
        for (key, value) in edges {
            self.edge_hint(&obj, &key, &value);
        }
        Ok(obj)
    }
    fn measure(&mut self, st: &State, text: &str) -> Result<String> {
        let rank = self.expr(st, formula(text)?)?;
        if !matches!(rank.0, Ty::Count | Ty::Integer | Ty::Literal) {
            return Err("@decreases requires an integer, array length or asIndex(n)".into());
        }
        self.check(st, &format!("(<= 0 {})", rank.1));
        Ok(rank.1)
    }
    // A recursive call may change every reachable object. No frame fact
    // survives by default, even for an alias absent from the argument list.
    fn summary(
        &mut self,
        caller: &mut State,
        mut local: State,
        node: P<Node>,
        anns: &[Annotation],
        rank: &str,
    ) -> Result<Term> {
        let f = node.as_function_declaration();
        for p in f.parameters().ok_or("missing parameters")?.nodes() {
            let param = p.as_parameter_declaration();
            let id = ident(param.name())?;
            let n = skip_type_parentheses(param.type_().ok_or("missing type")?);
            let ty = self.param_type(n)?;
            let value = local.env[&id].js()?;
            let tag = match n.kind() {
                Kind::NumberKeyword => Some("num"),
                Kind::BooleanKeyword => Some("bit"),
                Kind::ObjectKeyword => Some("obj"),
                Kind::StringKeyword => Some("txt"),
                Kind::SymbolKeyword => Some("symbol"),
                _ => None,
            };
            if let Some(tag) = tag {
                if tag == "symbol" {
                    self.check(&local, &format!("(symbolKey {value})"));
                } else {
                    self.check(&local, &format!("((_ is {tag}) {value})"));
                }
            }
            if ty != Ty::Js {
                let k = match ty {
                    Ty::Record => 4,
                    Ty::Array => 1,
                    Ty::Map => 2,
                    _ => 3,
                };
                self.check(
                    &local,
                    &format!("(and ((_ is obj) {value}) (= (kind (addr {value})) {k}))"),
                );
            }
            // Interpret the contract in exactly the formal parameter types.
            local.env.insert(id, Term(ty, value));
        }
        external::external_inputs(&mut local, anns)?;
        let outer = std::mem::replace(&mut self.entry, local.clone());
        self.spec = true;
        for a in anns.iter().filter(|a| a.kind == AnnotationKind::Requires) {
            let goal = self.cond(&local, formula(&a.text)?)?;
            self.check(&local, &goal);
            local.path = self.define("Bool", &format!("(and {} {goal})", local.path));
        }
        let next = self.measure(&local, rank)?;
        if let Some(previous) = &self.rank {
            self.check(&local, &format!("(< {next} {previous})"));
        }
        self.pending.push(node);
        self.apply_summary(caller, local, anns, outer)
    }
    fn apply_summary(
        &mut self,
        caller: &mut State,
        mut local: State,
        anns: &[Annotation],
        outer: State,
    ) -> Result<Term> {
        self.forget_bindings(&mut local);
        local.links = self.arbitrary("Links");
        local.heap = self.arbitrary("Heap");
        local.sizes = self.arbitrary("Sizes");
        local.order = "unstamped".into();
        local.base_order = self.arbitrary("Order");
        let value = Term(Ty::Js, self.arbitrary("V"));
        local.path = self.define("Bool", &format!("(and {} (data {}))", local.path, value.1));
        if anns.iter().any(|a| a.kind == AnnotationKind::Signals) {
            // Overlapping normal and exceptional postconditions must not
            // let a subsequent branch join discard either completion.
            let throwing = self.arbitrary("Bool");
            let mut err = local.clone();
            err.path = self.define("Bool", &format!("(and {} {throwing})", local.path));
            local.path = self.define("Bool", &format!("(and {} (not {throwing}))", local.path));
            err.env.insert("exception".into(), value.clone());
            self.summary_methods(&mut err, anns, AnnotationKind::Signals)?;
            self.constrain_exit(&mut err, anns, AnnotationKind::Signals)?;
            err.env.clone_from(&caller.env);
            self.errors.push((err, value.clone()));
        }
        local.env.insert("result".into(), value.clone());
        self.summary_methods(&mut local, anns, AnnotationKind::Ensures)?;
        self.constrain_exit(&mut local, anns, AnnotationKind::Ensures)?;
        self.entry = outer;
        self.spec = false;
        caller.path = local.path;
        caller.shapes = local.shapes;
        caller.lexical = local.lexical;
        caller.links = local.links;
        caller.heap = local.heap;
        caller.sizes = local.sizes;
        caller.order = local.order;
        caller.base_order = local.base_order;
        Ok(value)
    }
    fn constrain_exit(
        &mut self,
        local: &mut State,
        anns: &[Annotation],
        kind: AnnotationKind,
    ) -> Result<()> {
        for a in anns.iter().filter(|a| a.kind == kind) {
            let start = self.failures.len();
            let post = self.cond(local, formula(&a.text)?)?;
            // Definedness of the postcondition is proved in the callee's
            // separate obligation, so include it in the return relation.
            for bad in self.failures.split_off(start) {
                local.path = self.define("Bool", &format!("(and {} (not {bad}))", local.path));
            }
            local.path = self.define("Bool", &format!("(and {} {post})", local.path));
        }
        Ok(())
    }
    // Inline source bodies. A callee has fresh lexical bindings and its own
    // old(...) snapshot, but shares both stores with the caller.
    fn inline(&mut self, caller: &mut State, n: P<Node>) -> Result<Term> {
        let c = n.as_call_expression();
        let name = ident(c.expression())?;
        if caller.env.contains_key(&name) || c.question_dot_token().is_some() {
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
        let mut anns = annotations_for_node(self.file, node);
        infer::expand(node, &mut anns)?;
        if !anns.iter().any(|a| a.kind == AnnotationKind::Collections) {
            return Err("callee must use @collections".into());
        }
        let f = node.as_function_declaration();
        if anns.iter().any(|a| a.kind == AnnotationKind::Schedule) {
            return Err("scheduled functions require a separate entry proof".into());
        }
        if is_async_function(node) || f.asterisk_token().is_some() {
            return Err("expected synchronous collection function".into());
        }
        let params = f.parameters().ok_or("missing parameters")?.nodes();
        let args = c.arguments().nodes();
        if args.len() != params.len() {
            return Err("collection call arity mismatch".into());
        }
        let mut local = caller.clone();
        local.env.clear();
        for (param, &arg) in params.iter().zip(args) {
            let p = param.as_parameter_declaration();
            if p.initializer().is_some() || p.dot_dot_dot_token().is_some() {
                return Err("default and rest collection arguments are unsupported".into());
            }
            let id = ident(p.name())?;
            check_binding(&id)?;
            local.env.insert(id, self.expr(caller, arg)?);
        }
        if let Some(a) = anns.iter().find(|a| a.kind == AnnotationKind::Decreases) {
            if self.frame.active() {
                return Err("recursive effect summaries require explicit frame proof".into());
            }
            if self.file != self.root_file {
                return Err("cross-module recursive helper requires a local proof".into());
            }
            if self.trap_rank.is_some() {
                return Err("measured trap cannot use a separate recursive function summary".into());
            }
            return self.summary(caller, local, node, &anns, &a.text);
        }
        if self.calls.contains(&name) || self.calls.len() >= 8 {
            return Err("recursive or deep call requires @decreases".into());
        }
        external::external_inputs(&mut local, &anns)?;
        let outer = std::mem::replace(&mut self.entry, local.clone());
        let post = std::mem::take(&mut self.post);
        let outer_frame = std::mem::take(&mut self.frame);
        self.spec = true;
        for a in &anns {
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
        self.configure_frame(
            &local,
            f.body().ok_or("callee has no body")?,
            &anns,
            Some(&outer_frame),
        )?;
        self.spec = false;
        let mark = self.errors.len();
        self.calls.push(name);
        self.exits.push(Vec::new());
        for exit in self.block(local, f.body().ok_or("callee has no body")?)? {
            self.finish(exit, Term(Ty::Js, "undef".into()))?;
        }
        let exits = self.exits.pop().ok_or("missing return frame")?;
        self.calls.pop();
        self.unwind(mark, caller);
        self.entry = outer;
        self.frame = outer_frame;
        self.post = post;
        self.join(caller, exits)
    }
    fn join(&mut self, caller: &mut State, mut exits: Vec<(State, Term)>) -> Result<Term> {
        if exits.is_empty() {
            caller.path = "false".into();
            return Ok(Term(Ty::Js, "undef".into()));
        }
        let guards = exits.iter().map(|(st, _)| st.path.as_str()).collect::<Vec<_>>().join(" ");
        caller.path = self.define("Bool", &format!("(or {guards})"));
        let (mut joined, mut value) = exits.pop().ok_or("no normal collection return")?;
        for (st, v) in exits {
            if st.shapes != joined.shapes {
                return Err("incompatible prototype or handler changes at branch join".into());
            }
            let guard = st.path;
            for (id, left) in st.lexical {
                if let Some(right) = joined.lexical.get(&id) {
                    if right != &left {
                        let merged = self
                            .define("V", &format!("(ite {guard} {} {})", left.js()?, right.js()?));
                        joined.lexical.insert(id, Term(Ty::Js, merged));
                    }
                } else {
                    joined.lexical.insert(id, left);
                }
            }
            if st.links != joined.links {
                joined.links =
                    self.define("Links", &format!("(ite {guard} {} {})", st.links, joined.links));
            }
            joined.heap =
                self.define("Heap", &format!("(ite {guard} {} {})", st.heap, joined.heap));
            if st.base_order != joined.base_order {
                joined.base_order = self.define(
                    "Order",
                    &format!("(ite {guard} {} {})", st.base_order, joined.base_order),
                );
            }
            joined.order =
                self.define("Order", &format!("(ite {guard} {} {})", st.order, joined.order));
            joined.sizes =
                self.define("Sizes", &format!("(ite {guard} {} {})", st.sizes, joined.sizes));
            if value.0 == Ty::Bool && v.0 == Ty::Bool {
                value = Term(
                    Ty::Bool,
                    self.define("Bool", &format!("(ite {guard} {} {})", v.1, value.1)),
                );
                continue;
            }
            let ty = if value.0 == v.0 && matches!(v.0, Ty::Map | Ty::Array | Ty::Record | Ty::Set)
            {
                v.0
            } else {
                Ty::Js
            };
            value =
                Term(ty, self.define("V", &format!("(ite {guard} {} {})", v.js()?, value.js()?)));
        }
        caller.shapes = joined.shapes;
        caller.lexical = joined.lexical;
        caller.links = joined.links;
        caller.heap = joined.heap;
        caller.sizes = joined.sizes;
        caller.order = joined.order;
        caller.base_order = joined.base_order;
        Ok(value)
    }
    fn effect(&mut self, st: &mut State, n: P<Node>) -> Result<Term> {
        if n.kind() == Kind::AwaitExpression {
            return self.await_input(st, n);
        }
        if n.kind() == Kind::CallExpression
            && ident(n.as_call_expression().expression()).as_deref() == Ok("eval")
        {
            return self.direct_eval(st, n);
        }
        if let Some(id) = self.generated_method(st, n)? {
            return Ok(self.methods[id].value.clone());
        }
        if let Some(result) = self.object_effect(st, n)? {
            return Ok(result);
        }
        if let Some(result) = self.proxy_effect(st, n)? {
            return Ok(result);
        }
        if n.kind() == Kind::ParenthesizedExpression {
            return self.effect(st, n.as_parenthesized_expression().expression());
        }
        if n.kind() == Kind::BinaryExpression {
            let b = n.as_binary_expression();
            let op = b.operator_token().kind();
            if op == Kind::InstanceOfKeyword {
                return self.expr(st, n);
            }
            if !matches!(op, Kind::EqualsToken | Kind::AmpersandAmpersandToken | Kind::BarBarToken)
            {
                let a = self.effect(st, b.left())?;
                let b = self.effect(st, b.right())?;
                return self.combine(st, op, &a, &b);
            }
        }
        if n.kind() == Kind::CallExpression
            && chain::bare(n.as_call_expression().expression()).kind() == Kind::Identifier
        {
            if let Some(value) = self.call_saved(st, n)? {
                return Ok(value);
            }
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
                "TypeError" => {
                    let args = c.arguments().map_or(&[][..], |a| a.nodes());
                    match args {
                        [] => {}
                        [message] => {
                            let v = self.expr(st, *message)?.js()?;
                            self.check(st, &format!("((_ is txt) {v})"));
                        }
                        _ => return Err("expected optional TypeError message".into()),
                    }
                    return Ok(self.allocate(st, Ty::TypeError, "((as const Cells) hole)", "0"));
                }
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
            if let Some(Term(Ty::Binding, id)) = st.env.get(&name) {
                st.lexical.insert(id.clone(), x.clone());
            } else {
                st.env.insert(name, x.clone());
            }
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
        if matches!(method.as_str(), "is" | "isNaN" | "hasOwn") {
            return self.expr(st, n);
        }
        let r = self.receiver(st, p.expression(), &method)?;
        if matches!(method.as_str(), "set" | "add" | "delete" | "clear" | "push" | "pop") {
            self.access_frame(st, &r, "", true);
            if method == "pop" {
                self.access_frame(st, &r, "", false);
            }
        }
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
        self.scope.push(n);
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
        self.scope.pop();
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
                && (matches!(n.kind(), Kind::WhileStatement | Kind::ForOfStatement)
                    || for_each.is_some())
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
        if self.infer_heap
            && inv.is_empty()
            && n.kind() == Kind::WhileStatement
            && self.exits.is_empty()
        {
            for text in infer::invariants(*self.scope.last().ok_or("missing loop scope")?, n) {
                inv.push(formula(&text)?);
                let _ = writeln!(self.script, ";@inferred @invariant {text}");
            }
        }
        if let Some(call) = for_each {
            return self.traverse(st, call, &inv);
        }
        match n.kind() {
            Kind::ForOfStatement if !inv.is_empty() => return self.traverse(st, n, &inv),
            Kind::BreakStatement | Kind::ContinueStatement => {
                let it = self.iterations.last_mut().ok_or("expected traversal")?;
                if it.callback || !self.exits.is_empty() {
                    return Err("unexpected loop transfer".into());
                }
                if n.kind() == Kind::BreakStatement && n.as_break_statement().label().is_none() {
                    it.breaks.push(st);
                } else if n.kind() == Kind::ContinueStatement
                    && n.as_continue_statement().label().is_none()
                {
                    it.continues.push(st);
                } else {
                    return Err("unexpected label".into());
                }
                return Ok(Vec::new());
            }
            Kind::ForOfStatement if !self.iterations.is_empty() => {
                return Err("nested symbolic traversal".into());
            }
            Kind::ForOfStatement => return self.search(st, n),
            Kind::ThrowStatement => {
                let value = self.effect(&mut st, n.as_throw_statement().expression())?;
                self.errors.push((st, value));
                return Ok(Vec::new());
            }
            Kind::TryStatement => return self.try_block(st, n),
            Kind::WhileStatement => return self.induction(st, n, &inv),
            Kind::Block => return self.block(st, n),
            Kind::VariableStatement => {
                let list = n.as_variable_statement().declaration_list();
                if !list.flags().intersects(tsrs_ast::NodeFlags::Let | tsrs_ast::NodeFlags::Const) {
                    return Err("use let or const".into());
                }
                for d in list.as_variable_declaration_list().declarations().nodes() {
                    let decl = d.as_variable_declaration();
                    if decl.name().kind() == Kind::ObjectBindingPattern {
                        let value = self.effect(
                            &mut st,
                            decl.initializer().ok_or("missing revocable initializer")?,
                        )?;
                        self.bind_handle(
                            &mut st,
                            decl.name(),
                            &value,
                            list.flags().intersects(tsrs_ast::NodeFlags::Const)
                                && decl
                                    .initializer()
                                    .is_some_and(|v| v.kind() == Kind::CallExpression),
                        )?;
                        continue;
                    }
                    let name = ident(decl.name())?;
                    check_binding(&name)?;
                    let init = decl.initializer().ok_or("expected initializer")?;
                    let value = if init.kind() == Kind::ObjectLiteralExpression
                        && (self.uses_descriptors(&name)
                            || decl.type_().is_some_and(|ty| {
                                ty.kind() == Kind::TypeReference
                                    && ident(ty.as_type_reference_node().type_name()).as_deref()
                                        == Ok("ProxyHandler")
                            })) {
                        self.dynamic_literal(&mut st, init)?
                    } else {
                        self.effect(&mut st, init)?
                    };
                    if list.flags().intersects(tsrs_ast::NodeFlags::Const)
                        && decl.initializer().is_some_and(|v| {
                            matches!(v.kind(), Kind::NewExpression | Kind::CallExpression)
                        })
                        && matches!(value.0, Ty::Proxy | Ty::Handle)
                    {
                        self.capture(&name, &value);
                    }
                    let value = if list.flags().intersects(tsrs_ast::NodeFlags::Let)
                        && self.scope.last().is_some_and(|&scope| {
                            (assigned(scope, &name) && captured(scope, &name))
                                || mentions(scope, "eval")
                        }) {
                        let id = self.fresh();
                        self.eval_cells.insert(id.clone());
                        st.lexical.insert(id.clone(), value);
                        Term(Ty::Binding, id)
                    } else {
                        value
                    };
                    if crate::smt::recording()
                        && let Some(id) =
                            value.1.strip_prefix("(obj ").and_then(|s| s.strip_suffix(')'))
                        && id.starts_with('v')
                        && id[1..].bytes().all(|c| c.is_ascii_digit())
                    {
                        let _ = writeln!(self.script, ";@bind {id} {}", super::source_hash(&name));
                    }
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
                let test = self.effect(&mut st, branch.expression())?;
                let guard = self.boolean(&st, &test)?;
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
                if self.exits.is_empty()
                    && let Some(it) = self.iterations.iter_mut().rev().find(|it| it.callback)
                {
                    it.continues.push(st);
                    return Ok(Vec::new());
                }
                self.finish(st, value)?;
                return Ok(Vec::new());
            }
            _ => return Err(format!("unsupported symbolic statement {:?}", n.kind())),
        }
        Ok(vec![st])
    }
    fn finish(&mut self, mut st: State, value: Term) -> Result<()> {
        if self.defer == Some(self.exits.len()) {
            self.returns.push((st, value));
            return Ok(());
        }
        if let Some(frame) = self.exits.last_mut() {
            frame.push((st.clone(), value.clone()));
        }
        if self.async_root && self.calls.len() == 1 && self.exits.is_empty() {
            // Returning an object would itself perform another then lookup.
            self.check(&st, &format!("(not ((_ is obj) {}))", value.js()?));
        }
        self.preserve_frame(&st);
        if crate::smt::recording() && self.exits.is_empty() && self.calls.len() == 1 {
            if let Ok(v) = value.js() {
                self.observe(&st, "return", &v);
            } else {
                self.script.push_str(";@abstract result\n");
            }
        }
        if self.exits.is_empty() && self.calls.len() == 1 && crate::smt::full_heap() {
            let id = self.next;
            for (name, term) in [
                ("active", &st.path),
                ("cells", &st.heap),
                ("size", &st.sizes),
                ("links", &st.links),
                ("order", &st.order),
                ("baseOrder", &st.base_order),
            ] {
                crate::smt::watch(&mut self.script, &format!("exit{id}.{name}"), term);
            }
        }
        st.env.insert("result".into(), value);
        self.spec = true;
        for i in 0..self.post.len() {
            let goal = self.cond(&st, self.post[i])?;
            if crate::smt::recording() && self.exits.is_empty() && self.calls.len() == 1 {
                self.root_posts.insert(self.failures.len());
            }
            self.check(&st, &goal);
            if self.exits.is_empty()
                && self.calls.len() == 1
                && let Ok(v) = st.env["result"].js()
                && v.len() + goal.len() < 2048
            {
                crate::smt::watch(
                    &mut self.script,
                    "result",
                    &format!("(ite (and {} (not {goal})) {v} hole)", st.path),
                );
            }
        }
        self.spec = false;
        Ok(())
    }
    fn param_type(&self, node: P<Node>) -> Result<Ty> {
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
        Ok(ty)
    }
    fn param(&mut self, n: P<Node>) -> Result<()> {
        let p = n.as_parameter_declaration();
        let name = ident(p.name())?;
        check_binding(&name)?;
        if p.initializer().is_some() || p.dot_dot_dot_token().is_some() {
            return Err("default and rest collection arguments are unsupported".into());
        }
        let node = skip_type_parentheses(p.type_().ok_or("missing type")?);
        let ty = self.param_type(node)?;
        let sym = self.fresh();
        let _ = writeln!(self.script, "(declare-const {sym} V)");
        self.assume(&format!("(data {sym})"));
        if ty == Ty::Js {
            let tag = match node.kind() {
                Kind::ObjectKeyword => Some("obj"),
                Kind::NumberKeyword => Some("num"),
                Kind::StringKeyword => Some("txt"),
                Kind::SymbolKeyword => Some("symbol"),
                Kind::BooleanKeyword => Some("bit"),
                _ => None,
            };
            if let Some(t) = tag {
                if t == "symbol" {
                    self.assume(&format!("(symbolKey {sym})"));
                } else {
                    self.assume(&format!("((_ is {t}) {sym})"));
                }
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

fn mentions(n: P<Node>, name: &str) -> bool {
    (n.kind() == Kind::Identifier && n.as_identifier().text() == name)
        || n.for_each_child(&mut |c| mentions(c, name))
}
fn captured(n: P<Node>, name: &str) -> bool {
    if matches!(
        n.kind(),
        Kind::ArrowFunction
            | Kind::FunctionExpression
            | Kind::GetAccessor
            | Kind::SetAccessor
            | Kind::MethodDeclaration
    ) {
        return mentions(n, name);
    }
    n.for_each_child(&mut |c| captured(c, name))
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

pub(super) fn lower(
    node: P<Node>,
    file: P<SourceFile>,
    anns: &[Annotation],
    imports: &Sources,
) -> Result<Vec<String>> {
    // Prove the reachable induction hypotheses separately. This work list
    // handles mutually recursive functions without unfolding a call stack.
    let mut pending = vec![node];
    let mut checked = std::collections::BTreeSet::new();
    let mut queries = Vec::new();
    while let Some(current) = pending.pop() {
        let name = ident(current.name().ok_or("missing function name")?)?;
        if !checked.insert(name.clone()) {
            continue;
        }
        let annotations =
            if current == node { anns.to_vec() } else { annotations_for_node(file, current) };
        let mut expanded = annotations.clone();
        infer::expand(current, &mut expanded)?;
        let mut script = obligations(current, file, &expanded, &mut pending, imports)?;
        for a in &expanded[annotations.len()..] {
            let tag = match a.kind {
                AnnotationKind::Ensures => "ensures",
                AnnotationKind::Modifies => "modifies",
                _ => "decreases",
            };
            let _ = writeln!(script, ";@inferred {name} @{tag} {}", a.text);
        }
        queries.push(script);
    }
    Ok(queries)
}
fn obligations(
    node: P<Node>,
    file: P<SourceFile>,
    anns: &[Annotation],
    pending: &mut Vec<P<Node>>,
    imports: &Sources,
) -> Result<String> {
    if node.as_function_declaration().asterisk_token().is_some() {
        return Err("symbolic collections exclude generators".into());
    }
    let f = node.as_function_declaration();
    let schedule = schedule::parameter(node, anns)?;
    let mut b = Builder {
        infer_heap: anns.iter().any(|a| a.kind == AnnotationKind::Collections && a.text == "infer"),
        total_queue: if anns.iter().any(|a| a.kind == AnnotationKind::Total) {
            Some(schedule.ok_or("@total collections require @schedule")?.to_owned())
        } else {
            None
        },
        async_root: is_async_function(node),
        frame: frame::Frame::default(),
        field_candidates: BTreeMap::new(),
        loaded_candidates: BTreeMap::new(),
        opaque_code: std::collections::BTreeSet::new(),
        opaque_functions: Vec::new(),
        eval_cells: std::collections::BTreeSet::new(),
        compiled: Vec::new(),
        sources: BTreeMap::new(),
        chains: BTreeMap::new(),
        induction: None,
        imports: imports.clone(),
        root_file: file,
        effects: BTreeMap::new(),
        proxies: BTreeMap::new(),
        active_traps: Vec::new(),
        methods: Vec::new(),
        scope: Vec::new(),
        trap_rank: None,
        fresh: Vec::new(),
        method_bound: 0,
        trap_layouts: Vec::new(),
        iterations: Vec::new(),
        handles: BTreeMap::new(),
        revokers: BTreeMap::new(),
        symbols: Vec::new(),
        allocation_paths: BTreeMap::new(),
        errors: Vec::new(),
        returns: Vec::new(),
        defer: None,
        file,
        script: PRELUDE.into(),
        next: 0,
        failures: Vec::new(),
        root_posts: std::collections::BTreeSet::new(),
        entry: State {
            lexical: BTreeMap::new(),
            shapes: BTreeMap::new(),
            binder_depth: 0,
            env: BTreeMap::new(),
            heap: "h0".into(),
            links: "links0".into(),
            sizes: "s0".into(),
            order: "unstamped".into(),
            base_order: "order0".into(),
            path: "true".into(),
        },
        post: Vec::new(),
        rank: None,
        pending: Vec::new(),
        calls: vec![ident(f.name().ok_or("missing function name")?)?],
        exits: Vec::new(),
        spec: true,
        fuel: 20000,
    };
    for &p in f.parameters().ok_or("missing parameters")?.nodes() {
        if schedule.is_some_and(|q| ident(p.as_parameter_declaration().name()).as_deref() == Ok(q))
        {
            continue;
        }
        b.param(p)?;
    }
    external::external_inputs(&mut b.entry, anns)?;
    for ann in anns {
        let text = ann.text.replace(['\n', '\r'], " ").replace(';', "\\u003b");
        let _ = writeln!(b.script, ";@contract {:?} {text}", ann.kind);
    }
    let body = f.body().ok_or("missing collection function body")?;
    let start = tsrs_scanner::get_token_pos_of_node(node, file, false) as usize;
    let end = tsrs_scanner::get_token_pos_of_node(body, file, false) as usize;
    let signature = file.text().get(start..end).ok_or("invalid collection source range")?;
    let encoded = serde_json::to_string(signature).map_err(|e| e.to_string())?;
    let _ = writeln!(b.script, ";@contract Signature {}", encoded.replace(';', "\\u003b"));
    b.watch_inputs(body);
    let mut st = b.entry.clone();
    for a in anns {
        match a.kind {
            AnnotationKind::Requires => {
                let req = formula(&a.text)?;
                if req.kind() == Kind::CallExpression
                    && ident(req.as_call_expression().expression()).as_deref() == Ok("opaqueCode")
                {
                    let [arg] = req.as_call_expression().arguments().nodes() else {
                        return Err("opaqueCode expects one source input".into());
                    };
                    let value = st.binding(&ident(*arg)?).ok_or("missing source input")?.js()?;
                    st.path = b.define("Bool", &format!("(and {} ((_ is txt) {value}))", st.path));
                    b.opaque_code.insert(value);
                    continue;
                }
                if b.effect_clause(&st, req)? {
                    continue;
                }
                let cond = b.cond(&st, req)?;
                st.path = b.define("Bool", &format!("(and {} {cond})", st.path));
            }
            AnnotationKind::Ensures => b.post.push(formula(&a.text)?),
            _ => {}
        }
    }
    if anns.iter().any(|a| a.kind == AnnotationKind::Requires) {
        let _ = writeln!(b.script, ";@entry {}", st.path);
    }
    let framed = b.configure_frame(&st, body, anns, None)?;
    if framed && b.post.is_empty() {
        b.post.push(formula("true")?);
    }
    if b.post.is_empty() {
        return Err("@collections requires an @ensures clause".into());
    }
    for a in anns.iter().filter(|a| a.kind == AnnotationKind::Decreases) {
        if b.rank.is_some() {
            return Err("duplicate recursion measure".into());
        }
        if b.entry.env.keys().any(|id| assigned(f.body().unwrap_or(node), id)) {
            return Err("measured calls require stable parameter bindings".into());
        }
        b.rank = Some(b.measure(&st, &a.text)?);
    }
    let _ = writeln!(b.script, ";@begin {}", st.path);
    b.spec = false;
    if mentions(f.body().ok_or("missing function body")?, "eval") {
        for value in st.env.values_mut() {
            let id = b.fresh();
            b.eval_cells.insert(id.clone());
            st.lexical.insert(id.clone(), value.clone());
            *value = Term(Ty::Binding, id);
        }
    }
    let exits =
        if let Some(queue) = schedule { b.scheduled(st, body, queue)? } else { b.block(st, body)? };
    for exit in exits {
        b.finish(exit, Term(Ty::Js, "undef".into()))?;
    }
    if crate::smt::recording() {
        for (state, error) in b.errors.clone() {
            if let Ok(v) = error.js() {
                b.observe(&state, "throw", &v);
            } else {
                b.script.push_str(";@abstract exception\n");
            }
        }
    }
    // Equivalence compares the observed outcomes, even when the candidate
    // violates its declared postcondition. Retain every execution check,
    // including frame, callee and trap checks. Normal proofs keep all goals.
    if crate::smt::recording() {
        let safety = b
            .failures
            .iter()
            .enumerate()
            .filter(|(i, _)| !b.root_posts.contains(i))
            .map(|(_, goal)| goal.as_str())
            .collect::<Vec<_>>();
        let _ = writeln!(b.script, ";@end\n;@safety (or false {})", safety.join(" "));
    }
    b.check_signals(0, anns)?;
    let _ = writeln!(
        b.script,
        "(assert (or {}))\n(check-sat-using (then simplify solve-eqs elim-term-ite simplify smt))",
        b.failures.join(" ")
    );
    pending.append(&mut b.pending);
    Ok(b.script)
}
