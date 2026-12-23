//! Model Function construction by parsing a closed JS fragment. Source is
//! never executed by the checker. A witness is checked at each construction.
use super::{
    Builder, ExternalModuleIndicatorOptions, Kind, Node, P, Path, Result, ScriptKind,
    SourceFileParseOptions, State, Term, Ty, check_binding, ident, objects::Method,
    parse_source_file, proxy::text_key, string_literal_value,
};
use std::collections::{BTreeMap, BTreeSet};
#[derive(Clone)]
pub(super) struct Body {
    site: P<Node>,
    text: String,
    pub(super) strict: bool,
    pub(super) file: P<super::SourceFile>,
    pub(super) node: P<Node>,
    pub(super) captures: BTreeMap<String, Term>,
}

pub(super) fn constructor(mut n: P<Node>) -> Option<&'static [P<Node>]> {
    loop {
        match n.kind() {
            Kind::AsExpression => n = n.as_as_expression().expression(),
            Kind::ParenthesizedExpression => n = n.as_parenthesized_expression().expression(),
            _ => break,
        }
    }
    let (callee, args) = match n.kind() {
        Kind::CallExpression => {
            let c = n.as_call_expression();
            if c.question_dot_token().is_some() {
                return None;
            }
            (c.expression(), c.arguments().nodes())
        }
        Kind::NewExpression => {
            let c = n.as_new_expression();
            (c.expression(), c.arguments().map_or(&[][..], |a| a.nodes()))
        }
        _ => return None,
    };
    (ident(callee).as_deref() == Ok("Function")).then_some(args)
}

// Only parameter references, literal values and direct field operations.
// In particular no lexical captures, implicit globals or embedded calls.
fn expression(n: P<Node>, params: &BTreeSet<String>) -> bool {
    match n.kind() {
        Kind::Identifier => ident(n).is_ok_and(|s| params.contains(&s) || s == "undefined"),
        Kind::TrueKeyword | Kind::FalseKeyword | Kind::NullKeyword => true,
        Kind::NumericLiteral => {
            let t = n.as_numeric_literal().text();
            t == "0" || (!t.starts_with('0') && t.bytes().all(|b| b.is_ascii_digit()))
        }
        Kind::PropertyAccessExpression => {
            let p = n.as_property_access_expression();
            p.question_dot_token().is_none()
                && ident(p.expression()).is_ok_and(|s| params.contains(&s))
        }
        Kind::ParenthesizedExpression => {
            expression(n.as_parenthesized_expression().expression(), params)
        }
        Kind::PrefixUnaryExpression => {
            let p = n.as_prefix_unary_expression();
            matches!(p.operator(), Kind::MinusToken | Kind::ExclamationToken)
                && expression(p.operand(), params)
        }
        Kind::BinaryExpression => {
            let b = n.as_binary_expression();
            matches!(
                b.operator_token().kind(),
                Kind::EqualsEqualsEqualsToken
                    | Kind::ExclamationEqualsEqualsToken
                    | Kind::PlusToken
                    | Kind::MinusToken
                    | Kind::AsteriskToken
                    | Kind::LessThanToken
                    | Kind::GreaterThanToken
                    | Kind::LessThanEqualsToken
                    | Kind::GreaterThanEqualsToken
            ) && expression(b.left(), params)
                && expression(b.right(), params)
        }
        _ => false,
    }
}
fn valid_statement(n: P<Node>, params: &BTreeSet<String>, strict: bool) -> bool {
    match n.kind() {
        Kind::ReturnStatement => {
            n.as_return_statement().expression().is_none_or(|v| expression(v, params))
        }
        Kind::ThrowStatement => expression(n.as_throw_statement().expression(), params),
        Kind::ExpressionStatement if strict => {
            let e = n.as_expression_statement().expression();
            if e.kind() != Kind::BinaryExpression {
                return false;
            }
            let b = e.as_binary_expression();
            b.operator_token().kind() == Kind::EqualsToken
                && b.left().kind() == Kind::PropertyAccessExpression
                && expression(b.left(), params)
                && expression(b.right(), params)
        }
        _ => false,
    }
}
fn safe_char(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b" \t\r\n_$.;=!+-*<>()".contains(&b)
}
impl Builder {
    fn opaque_fragment(&self, st: &State, arg: P<Node>) -> bool {
        ident(arg)
            .ok()
            .and_then(|id| st.binding(&id))
            .is_some_and(|x| self.opaque_code.contains(&x.1))
    }

    // Parse a direct strict eval as a script. Only validated expressions can
    // enter the lowerer. Each statement observes the preceding live store.
    pub(super) fn direct_eval(&mut self, st: &mut State, n: P<Node>) -> Result<Term> {
        let c = n.as_call_expression();
        if self.spec
            || st.binder_depth != 0
            || c.question_dot_token().is_some()
            || st.env.contains_key("eval")
            || self.imports.contains_key("eval")
            || self
                .file
                .statements
                .nodes()
                .iter()
                .any(|d| d.name().is_some_and(|id| ident(id).as_deref() == Ok("eval")))
        {
            return Err("expected unshadowed direct eval".into());
        }
        let undefined = Term(Ty::Js, "undef".into());
        let arg = match c.arguments().nodes() {
            [] => return Ok(undefined),
            [arg] => *arg,
            _ => return Err("expected one eval argument".into()),
        };
        if self.opaque_fragment(st, arg) {
            if self.calls.len() != 1
                || !self.active_traps.is_empty()
                || !self.iterations.is_empty()
                || self.rank.is_some()
            {
                return Err("opaque direct eval needs a nonrecursive entry frame".into());
            }
            return self.opaque_effect(st, None, "eval");
        }
        if arg.kind() != Kind::StringLiteral
            && arg.kind() != Kind::BinaryExpression
            && !(arg.kind() == Kind::Identifier
                && st.binding(&ident(arg)?).is_some_and(|v| self.sources.contains_key(&v.1)))
        {
            let v = self.effect(st, arg)?;
            self.check(st, &format!("(not ((_ is txt) {}))", v.js()?));
            return Ok(v);
        }
        let text = self.source_fragment(st, arg)?;
        if !text.bytes().all(safe_char) {
            return Err("unsupported eval syntax".into());
        }
        let path = "/direct-eval.js".to_owned();
        let file = parse_source_file(
            SourceFileParseOptions {
                file_name: path.clone(),
                path: Path::new(path),
                external_module_indicator_options: ExternalModuleIndicatorOptions::default(),
            },
            &text,
            ScriptKind::JS,
        );
        if !file.diagnostics().is_empty() {
            return Err("invalid eval source".into());
        }
        let names = st.env.keys().cloned().collect::<BTreeSet<_>>();
        let mut result = undefined.clone();
        for &stmt in file.statements.nodes() {
            match stmt.kind() {
                Kind::EmptyStatement => {}
                Kind::ThrowStatement if valid_statement(stmt, &names, true) => {
                    let thrown = self.effect(st, stmt.as_throw_statement().expression())?;
                    self.errors.push((st.clone(), thrown));
                    st.path = "false".into();
                    return Ok(undefined);
                }
                Kind::ExpressionStatement => {
                    let e = stmt.as_expression_statement().expression();
                    let lexical = e.kind() == Kind::BinaryExpression && {
                        let b = e.as_binary_expression();
                        b.operator_token().kind() == Kind::EqualsToken
                            && ident(b.left()).ok().and_then(|name| st.env.get(&name)).is_some_and(
                                |x| x.0 == Ty::Binding && self.eval_cells.contains(&x.1),
                            )
                            && expression(b.right(), &names)
                    };
                    if !lexical && !expression(e, &names) && !valid_statement(stmt, &names, true) {
                        return Err(
                            "unsupported direct eval expression or immutable binding".into()
                        );
                    }
                    result = self.effect(st, e)?;
                }
                _ => return Err("unsupported direct eval statement".into()),
            }
        }
        Ok(result)
    }
    // Strings are sequences of hexadecimal UTF-16 code units in the SMT
    // model. Require a *single* identifier so interpolation cannot add JS.
    pub(super) fn identifier_key(key: &str) -> String {
        let units = |bytes: &[u8]| {
            bytes.iter().map(|b| format!("(str.to_re \"{b:04x}\")")).collect::<Vec<_>>().join(" ")
        };
        let first = units(b"abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ_$");
        let digit = units(b"0123456789");
        format!(
            "(and {} (str.in_re (sv {key}) (let ((head (re.union {first}))) (re.++ head (re.* (re.union head {digit}))))))",
            Self::data_key(key)
        )
    }
    fn computed_source(
        &mut self,
        st: &State,
        body: P<Node>,
        params: &BTreeSet<String>,
    ) -> Result<Option<(String, Term)>> {
        fn plus(n: P<Node>) -> Option<(P<Node>, P<Node>)> {
            if n.kind() != Kind::BinaryExpression {
                return None;
            }
            let b = n.as_binary_expression();
            (b.operator_token().kind() == Kind::PlusToken).then_some((b.left(), b.right()))
        }
        let Some((mut prefix, mut field)) = plus(body) else { return Ok(None) };
        if string_literal_value(field).as_deref() == Some(";") {
            let Some(parts) = plus(prefix) else { return Ok(None) };
            (prefix, field) = parts;
        }
        if field.kind() != Kind::Identifier {
            return Ok(None);
        }
        let Some(template) = string_literal_value(prefix) else { return Ok(None) };
        for name in params {
            for verb in ["return", "throw"] {
                if template == format!("{verb} {name}.") {
                    let value = self.expr(st, field)?.js()?;
                    if self.sources.contains_key(&value) {
                        return Ok(None);
                    }
                    self.check(st, &Self::identifier_key(&value));
                    return Ok(Some((format!("{verb} {name}[__key];"), Term(Ty::Key, value))));
                }
            }
        }
        Ok(None)
    }
    fn source_fragment(&mut self, st: &State, n: P<Node>) -> Result<String> {
        match n.kind() {
            Kind::StringLiteral => {
                string_literal_value(n).ok_or_else(|| "invalid source literal".into())
            }
            Kind::ParenthesizedExpression => {
                self.source_fragment(st, n.as_parenthesized_expression().expression())
            }
            Kind::BinaryExpression
                if n.as_binary_expression().operator_token().kind() == Kind::PlusToken =>
            {
                let b = n.as_binary_expression();
                Ok(self.source_fragment(st, b.left())? + &self.source_fragment(st, b.right())?)
            }
            Kind::Identifier => {
                let value = self.expr(st, n)?.js()?;
                let source = self
                    .sources
                    .get(&value)
                    .cloned()
                    .ok_or("dynamic source needs functionSource(input, literal)")?;
                self.check(st, &format!("(= {value} {})", text_key(&source)));
                Ok(source)
            }
            _ => Err("expected string fragments in Function".into()),
        }
    }
    pub(super) fn generated_body(&mut self, st: &State, n: P<Node>) -> Result<Option<Body>> {
        let Some(args) = constructor(n) else { return Ok(None) };
        if st.env.contains_key("Function")
            || self.imports.contains_key("Function")
            || self
                .file
                .statements
                .nodes()
                .iter()
                .any(|d| d.name().is_some_and(|id| ident(id).as_deref() == Ok("Function")))
        {
            return Err("shadowed Function constructor".into());
        }
        if args.iter().any(|&a| self.opaque_fragment(st, a)) {
            for &a in args {
                if a.kind() != Kind::StringLiteral && !self.opaque_fragment(st, a) {
                    return Err("opaque Function expects string inputs".into());
                }
            }
            if !self.opaque_functions.contains(&n) {
                self.opaque_functions.push(n);
            }
            return Ok(Some(Body {
                site: n,
                text: String::new(),
                strict: false,
                file: self.file,
                node: n,
                captures: BTreeMap::new(),
            }));
        }
        let names = args.split_last().map_or(&[][..], |(_, names)| names);
        let mut params = BTreeSet::new();
        let mut ordered = Vec::new();
        for &arg in names {
            let name = self.source_fragment(st, arg)?;
            check_binding(&name)?;
            if name.is_empty()
                || !name.bytes().enumerate().all(|(i, b)| {
                    matches!(b, b'_' | b'$')
                        || b.is_ascii_alphabetic()
                        || (i > 0 && b.is_ascii_digit())
                })
                || matches!(
                    name.as_str(),
                    "arguments"
                        | "__key"
                        | "eval"
                        | "anonymous"
                        | "this"
                        | "super"
                        | "return"
                        | "throw"
                        | "new"
                        | "class"
                        | "function"
                        | "var"
                        | "const"
                        | "true"
                        | "false"
                        | "null"
                        | "await"
                        | "yield"
                        | "let"
                        | "implements"
                        | "interface"
                        | "package"
                        | "private"
                        | "protected"
                        | "public"
                        | "static"
                        | "enum"
                )
                || !params.insert(name.clone())
            {
                return Err("invalid generated parameter".into());
            }
            ordered.push(name);
        }
        let mut captures = BTreeMap::new();
        let source = if let Some(&body) = args.last() {
            if let Some((source, key)) = self.computed_source(st, body, &params)? {
                captures.insert("__key".into(), key);
                source
            } else {
                self.source_fragment(st, body)?
            }
        } else {
            String::new()
        };
        // Function does not inherit strictness from the containing module.
        // Our write semantics require an explicit strict directive.
        let directive =
            source.strip_prefix("\"use strict\";").or_else(|| source.strip_prefix("'use strict';"));
        let strict = directive.is_some();
        let source = directive.unwrap_or(&source);
        if captures.is_empty() && !source.bytes().all(safe_char) {
            return Err("unsupported generated source syntax".into());
        }
        let text = format!("function anonymous({}){{\n{source}\n}}", ordered.join(","));
        // Share parsed code at the same site, never the function object.
        if let Some(old) = self
            .compiled
            .iter()
            .find(|old| old.site == n && old.strict == strict && old.text == text)
        {
            return Ok(Some(Body { captures, ..old.clone() }));
        }
        let path = "/generated.js".to_owned();
        let file = parse_source_file(
            SourceFileParseOptions {
                file_name: path.clone(),
                path: Path::new(path),
                external_module_indicator_options: ExternalModuleIndicatorOptions::default(),
            },
            &text,
            ScriptKind::JS,
        );
        let [node] = file.statements.nodes() else {
            return Err("invalid generated function".into());
        };
        if !file.diagnostics().is_empty()
            || node.kind() != Kind::FunctionDeclaration
            || (captures.is_empty()
                && !node.body().is_some_and(|body| {
                    body.as_block()
                        .statements()
                        .nodes()
                        .iter()
                        .all(|&s| valid_statement(s, &params, strict))
                }))
        {
            return Err("unsupported generated function body".into());
        }
        let body = Body { site: n, strict, text, file, node: *node, captures };
        self.compiled.push(body.clone());
        Ok(Some(body))
    }
    pub(super) fn generated_method(&mut self, st: &mut State, n: P<Node>) -> Result<Option<usize>> {
        let Some(Body { file, node, captures, .. }) = self.generated_body(st, n)? else {
            return Ok(None);
        };
        if self.opaque_functions.contains(&node) {
            // Parsing dynamic strings can itself throw, before any body runs.
            let failed = self.arbitrary("Bool");
            let mut err = st.clone();
            let v = self.arbitrary("V");
            err.path = self.define("Bool", &format!("(and {} {failed} ((_ is obj) {v}))", st.path));
            self.errors.push((err, Term(Ty::Js, v)));
            st.path = self.define("Bool", &format!("(and {} (not {failed}))", st.path));
        }
        let value = self.allocate(st, Ty::Callable, "((as const Cells) hole)", "0");
        self.methods.push(Method { file, node, captures, value });
        Ok(Some(self.methods.len() - 1))
    }
}
