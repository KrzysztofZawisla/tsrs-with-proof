//! AST-based instrumented TypeScript emission.
//!
//! The proof IR is lowered into synthetic TypeScript AST nodes through
//! `NodeFactory`; the standard printer turns those nodes into source for the
//! normal checker and emitter.  No generated program text is spliced by hand.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

use tsrs_ast::{
    ExternalModuleIndicatorOptions, Kind, Node, NodeFactory, NodeFlags, NodeList, SourceFile,
    SourceFileParseOptions, TokenFlags,
};
use tsrs_core::tspath::Path;
use tsrs_core::{NewLineKind, P, alloc_str};
use tsrs_printer::emitcontext::{EmitContext, new_emit_context};
use tsrs_printer::{PrintHandlers, PrinterOptions, new_printer};

use crate::ir::{
    BoolExpr, CmpOp, Expr, Function, NumExpr, Program, ScalarLiteral, StaticOperand, Stmt,
    StringExpr, Type,
};
use crate::names::NameAllocator;
use crate::vc::collect_calls;

#[derive(Default)]
struct JsNames {
    nums: BTreeMap<String, String>,
    bools: BTreeMap<String, String>,
    div_helper: String,
    ieee: bool,
}

impl JsNames {
    fn for_code(function: &Function, div_helper: &str) -> JsNames {
        let mut names = JsNames {
            ieee: function.arithmetic == crate::ir::Arithmetic::Ieee754,
            div_helper: div_helper.to_owned(),
            ..Default::default()
        };
        for param in &function.params {
            names.nums.insert(param.name.clone(), param.name.clone());
            names.bools.insert(param.name.clone(), param.name.clone());
        }
        names
    }

    fn for_contract(
        function: &Function,
        div_helper: &str,
        program_names: &BTreeSet<String>,
    ) -> JsNames {
        let mut allocator = NameAllocator::new(program_names.clone());
        let mut names = JsNames {
            ieee: function.arithmetic == crate::ir::Arithmetic::Ieee754,
            div_helper: div_helper.to_owned(),
            ..Default::default()
        };
        for param in &function.params {
            names.nums.insert(param.name.clone(), param.name.clone());
            names.bools.insert(param.name.clone(), param.name.clone());
            let old_name = allocator.fresh(&format!("__old_{}", param.name));
            names.nums.insert(format!("old({})", param.name), old_name.clone());
            names.bools.insert(format!("old({})", param.name), old_name);
        }
        let result_name = allocator.fresh("__result");
        names.nums.insert("result".to_owned(), result_name.clone());
        names.bools.insert("result".to_owned(), result_name);
        names
    }

    fn num(&self, name: &str) -> String {
        self.nums.get(name).cloned().unwrap_or_else(|| name.to_owned())
    }

    fn bool(&self, name: &str) -> String {
        self.bools.get(name).cloned().unwrap_or_else(|| name.to_owned())
    }
}

fn collect_stmt_bindings(statements: &[Stmt], bindings: &mut BTreeSet<String>) {
    for statement in statements {
        match statement {
            Stmt::Let { name, value, .. } | Stmt::Assign { name, value } => {
                bindings.insert(name.clone());
                collect_expr_bindings(value, bindings);
            }
            Stmt::AssignIndex { name, value, .. } => {
                bindings.insert(name.value.clone());
                collect_expr_bindings(value, bindings);
            }
            Stmt::AssignDynamicIndex { name, index, value, .. } => {
                bindings.insert(name.value.clone());
                collect_num_bindings(index, bindings);
                collect_expr_bindings(value, bindings);
            }
            Stmt::ArrayCopy { destination, .. } => {
                bindings.insert(destination.clone());
            }
            Stmt::ArrayPush { value, destination, .. } => {
                if let Some(destination) = destination {
                    bindings.insert(destination.clone());
                }
                collect_expr_bindings(value, bindings);
            }
            Stmt::ArrayPop { destination, .. } => {
                if let Some(destination) = destination {
                    bindings.insert(destination.clone());
                }
            }
            Stmt::If { then_branch, else_branch, .. } => {
                collect_stmt_bindings(then_branch, bindings);
                collect_stmt_bindings(else_branch, bindings);
            }
            Stmt::While { first_var, body, .. } => {
                if let Some(name) = first_var {
                    bindings.insert(name.clone());
                }
                collect_stmt_bindings(body, bindings);
            }
            Stmt::ForOfVar { name, iterable, done, skip, body, .. } => {
                bindings.insert(name.clone());
                bindings.insert(iterable.value.clone());
                bindings.insert(done.clone());
                bindings.insert(skip.clone());
                collect_stmt_bindings(body, bindings);
            }
            Stmt::Try { try_block, catch_param, catch_block, finally_block } => {
                collect_stmt_bindings(try_block, bindings);
                if let Some(name) = catch_param {
                    bindings.insert(name.clone());
                }
                if let Some(block) = catch_block {
                    collect_stmt_bindings(block, bindings);
                }
                collect_stmt_bindings(finally_block, bindings);
            }
            Stmt::Block(statements) => collect_stmt_bindings(statements, bindings),
            Stmt::Return(Some(expression), _)
            | Stmt::Throw(expression)
            | Stmt::Expr(expression) => collect_expr_bindings(expression, bindings),
            Stmt::Return(None, _)
            | Stmt::Jump { .. }
            | Stmt::Break
            | Stmt::Continue
            | Stmt::Assert(..)
            | Stmt::Assume(..) => {}
        }
    }
}

fn collect_expr_bindings(expression: &Expr, bindings: &mut BTreeSet<String>) {
    match expression {
        Expr::Await(value) => collect_expr_bindings(value, bindings),
        Expr::Num(value) => collect_num_bindings(value, bindings),
        Expr::Bool(value) => collect_bool_bindings(value, bindings),
        Expr::Call { args, .. } => {
            for argument in args {
                collect_expr_bindings(argument, bindings);
            }
        }
        Expr::Array(elements) | Expr::BoolArray(elements) => {
            for element in elements {
                collect_expr_bindings(element, bindings);
            }
        }
        Expr::StringArray(elements) => {
            for element in elements {
                collect_string_bindings(element, bindings);
            }
        }
        Expr::StringConcat { left, right } => {
            collect_string_bindings(left, bindings);
            collect_string_bindings(right, bindings);
        }
        Expr::StringSplit { object, separator, limit } => {
            collect_string_bindings(object, bindings);
            collect_string_bindings(separator, bindings);
            if let Some(limit) = limit {
                collect_num_bindings(limit, bindings);
            }
        }
        Expr::StringArrayIndex { array, .. } => collect_expr_bindings(array, bindings),
        Expr::StringValue(value) | Expr::DynamicError(value) => {
            collect_string_bindings(value, bindings);
        }
        Expr::Record(fields) => {
            for (_, value) in fields {
                collect_expr_bindings(value, bindings);
            }
        }
        Expr::Field { .. }
        | Expr::Var(_)
        | Expr::Error(_)
        | Expr::String(_)
        | Expr::Index { .. } => {}
    }
}

fn collect_num_bindings(expression: &NumExpr, bindings: &mut BTreeSet<String>) {
    match expression {
        NumExpr::Await(value) | NumExpr::Neg(value) => collect_num_bindings(value, bindings),
        NumExpr::Add(left, right)
        | NumExpr::Sub(left, right)
        | NumExpr::Mul(left, right)
        | NumExpr::Div { left, right, .. } => {
            collect_num_bindings(left, bindings);
            collect_num_bindings(right, bindings);
        }
        NumExpr::Call { args, .. } | NumExpr::StringMethod { args, .. } => {
            for argument in args {
                collect_expr_bindings(argument, bindings);
            }
        }
        NumExpr::StringLength(value) => collect_string_bindings(value, bindings),
        NumExpr::Ite { cond, then_value, else_value } => {
            collect_bool_bindings(cond, bindings);
            collect_num_bindings(then_value, bindings);
            collect_num_bindings(else_value, bindings);
        }
        NumExpr::DynamicIndex { index, .. } => collect_num_bindings(index, bindings),
        NumExpr::Decimal(_)
        | NumExpr::Const(_)
        | NumExpr::Var(_)
        | NumExpr::Index { .. }
        | NumExpr::Length { .. } => {}
    }
}

fn collect_bool_bindings(expression: &BoolExpr, bindings: &mut BTreeSet<String>) {
    match expression {
        BoolExpr::Await(value) | BoolExpr::Not(value) => collect_bool_bindings(value, bindings),
        BoolExpr::And(left, right)
        | BoolExpr::Or(left, right)
        | BoolExpr::Implies(left, right)
        | BoolExpr::Iff(left, right) => {
            collect_bool_bindings(left, bindings);
            collect_bool_bindings(right, bindings);
        }
        BoolExpr::Compare(_, left, right) => {
            collect_num_bindings(left, bindings);
            collect_num_bindings(right, bindings);
        }
        BoolExpr::StringEq { left, right } => {
            collect_string_bindings(left, bindings);
            collect_string_bindings(right, bindings);
        }
        BoolExpr::StringMethod { object, args, .. } => {
            collect_string_bindings(object, bindings);
            for argument in args {
                collect_expr_bindings(argument, bindings);
            }
        }
        BoolExpr::Call { args, .. } => {
            for argument in args {
                collect_expr_bindings(argument, bindings);
            }
        }
        BoolExpr::Ite { cond, then_value, else_value } => {
            collect_bool_bindings(cond, bindings);
            collect_bool_bindings(then_value, bindings);
            collect_bool_bindings(else_value, bindings);
        }
        BoolExpr::DynamicIndex { index, .. } => collect_num_bindings(index, bindings),
        BoolExpr::ArrayIndex { .. } | BoolExpr::True | BoolExpr::False | BoolExpr::Var(_) => {}
    }
}

fn collect_string_bindings(expression: &StringExpr, bindings: &mut BTreeSet<String>) {
    match expression {
        StringExpr::Await(value) => collect_string_bindings(value, bindings),
        StringExpr::Concat(left, right) => {
            collect_string_bindings(left, bindings);
            collect_string_bindings(right, bindings);
        }
        StringExpr::ArrayIndex { array, .. } => collect_string_bindings(array, bindings),
        StringExpr::Method { object, args, .. } => {
            collect_string_bindings(object, bindings);
            for argument in args {
                collect_expr_bindings(argument, bindings);
            }
        }
        StringExpr::Const(_) | StringExpr::Var(_) | StringExpr::Index { .. } => {}
    }
}

fn function_bindings(function: &Function) -> BTreeSet<String> {
    let mut bindings: BTreeSet<String> =
        function.params.iter().map(|param| param.name.clone()).collect();
    collect_stmt_bindings(&function.body, &mut bindings);
    bindings
}

fn program_identifiers(program: &Program) -> BTreeSet<String> {
    let mut names = BTreeSet::new();
    for function in &program.functions {
        names.insert(function.name.clone());
        names.extend(function_bindings(function));
    }
    names
}

fn ts_type(factory: &NodeFactory, ty: Type) -> P<Node> {
    match ty {
        Type::Number => factory.new_keyword_type_node(Kind::NumberKeyword),
        Type::Boolean => factory.new_keyword_type_node(Kind::BooleanKeyword),
        Type::Void => factory.new_keyword_type_node(Kind::VoidKeyword),
        Type::String => factory.new_keyword_type_node(Kind::StringKeyword),
        Type::NumberArray => {
            factory.new_array_type_node(factory.new_keyword_type_node(Kind::NumberKeyword))
        }
        Type::StringArray => {
            factory.new_array_type_node(factory.new_keyword_type_node(Kind::StringKeyword))
        }
        Type::BooleanArray => {
            factory.new_array_type_node(factory.new_keyword_type_node(Kind::BooleanKeyword))
        }
        Type::Record => factory.new_keyword_type_node(Kind::ObjectKeyword),
    }
}

struct AstEmitter {
    factory: NodeFactory,
    emit_context: P<EmitContext>,
    emission_names: BTreeMap<String, String>,
}

impl AstEmitter {
    fn new(emission_names: BTreeMap<String, String>) -> AstEmitter {
        AstEmitter {
            factory: NodeFactory::default(),
            emit_context: new_emit_context(),
            emission_names,
        }
    }

    fn emission_name(&self, name: &str) -> String {
        self.emission_names.get(name).cloned().unwrap_or_else(|| name.to_owned())
    }

    fn id(&self, name: &str) -> P<Node> {
        self.factory.new_identifier(alloc_str(name))
    }

    fn token(&self, kind: Kind) -> P<Node> {
        self.factory.new_token(kind)
    }

    fn string(&self, value: &str) -> P<Node> {
        self.factory.new_string_literal(alloc_str(value), TokenFlags::None)
    }

    fn number(&self, text: &str) -> P<Node> {
        self.factory.new_numeric_literal(alloc_str(text), TokenFlags::None)
    }

    fn scalar_literal(&self, literal: &ScalarLiteral) -> P<Node> {
        match literal {
            ScalarLiteral::Number(value) => self.number(&value.to_string()),
            ScalarLiteral::Boolean(true) => self.factory.new_keyword_expression(Kind::TrueKeyword),
            ScalarLiteral::Boolean(false) => {
                self.factory.new_keyword_expression(Kind::FalseKeyword)
            }
            ScalarLiteral::String(value) => self.string(value),
        }
    }

    fn list(&self, nodes: Vec<P<Node>>) -> P<NodeList> {
        self.factory.new_node_list(nodes)
    }

    fn block(&self, statements: Vec<P<Node>>) -> P<Node> {
        self.factory.new_block(self.list(statements), true)
    }

    fn paren(&self, expression: P<Node>) -> P<Node> {
        self.factory.new_parenthesized_expression(expression)
    }

    fn binary(&self, left: P<Node>, operator: Kind, right: P<Node>) -> P<Node> {
        self.factory.new_binary_expression(None, left, None, self.token(operator), right)
    }

    fn not(&self, expression: P<Node>) -> P<Node> {
        self.factory.new_prefix_unary_expression(Kind::ExclamationToken, expression)
    }

    fn neg(&self, expression: P<Node>) -> P<Node> {
        self.factory.new_prefix_unary_expression(Kind::MinusToken, expression)
    }

    fn non_null(&self, expression: P<Node>) -> P<Node> {
        self.factory.new_non_null_expression(expression, NodeFlags::None)
    }

    fn as_type(&self, expression: P<Node>, ty: Type) -> P<Node> {
        self.factory.new_as_expression(expression, ts_type(&self.factory, ty))
    }

    fn property(&self, object: P<Node>, name: &str) -> P<Node> {
        self.factory.new_property_access_expression(object, None, self.id(name), NodeFlags::None)
    }

    fn element(&self, object: P<Node>, index: P<Node>) -> P<Node> {
        self.factory.new_element_access_expression(object, None, index, NodeFlags::None)
    }

    fn callee(&self, name: &str) -> P<Node> {
        let mut parts = name.split('.');
        let first = parts.next().unwrap_or(name);
        let mut node = self.id(first);
        for part in parts {
            node = self.property(node, part);
        }
        node
    }

    fn atom(&self, name: &str) -> P<Node> {
        self.callee(name)
    }

    fn call(&self, callee: P<Node>, args: Vec<P<Node>>) -> P<Node> {
        self.factory.new_call_expression(callee, None, None, self.list(args), NodeFlags::None)
    }

    fn args(&self, args: &[Expr], names: &JsNames) -> Result<Vec<P<Node>>, String> {
        args.iter().map(|argument| self.expr(argument, names)).collect()
    }

    fn throw_error(&self, message: &str) -> P<Node> {
        self.factory.new_throw_statement(self.factory.new_new_expression(
            self.id("Error"),
            None,
            Some(self.list(vec![self.string(message)])),
        ))
    }

    fn if_throw(&self, condition: P<Node>, message: &str) -> P<Node> {
        self.factory.new_if_statement(self.not(condition), self.throw_error(message), None)
    }

    fn expr_statement(&self, expression: P<Node>) -> P<Node> {
        self.factory.new_expression_statement(expression)
    }

    fn assign_statement(&self, target: P<Node>, value: P<Node>) -> P<Node> {
        self.expr_statement(self.binary(target, Kind::EqualsToken, value))
    }

    fn let_statement(
        &self,
        constant: bool,
        name: &str,
        ty: Option<Type>,
        initializer: P<Node>,
    ) -> P<Node> {
        let flags = if constant { NodeFlags::Const } else { NodeFlags::Let };
        let declaration = self.factory.new_variable_declaration(
            self.id(name),
            None,
            ty.map(|ty| ts_type(&self.factory, ty)),
            Some(initializer),
        );
        let list = self.factory.new_variable_declaration_list(self.list(vec![declaration]), flags);
        self.factory.new_variable_statement(None, list)
    }

    fn static_node<T: ToString>(&self, operand: &StaticOperand<T>) -> P<Node> {
        let text = operand.value.to_string();
        let mut node =
            if !text.is_empty() && text.chars().all(|character| character.is_ascii_digit()) {
                self.number(&text)
            } else {
                self.id(&text)
            };
        for _ in 0..operand.awaits {
            node = self.paren(self.factory.new_await_expression(node));
        }
        node
    }

    fn string_expr(&self, expression: &StringExpr, names: &JsNames) -> Result<P<Node>, String> {
        match expression {
            StringExpr::Await(value) => {
                Ok(self.paren(self.factory.new_await_expression(self.string_expr(value, names)?)))
            }
            StringExpr::Const(value) => Ok(self.string(value)),
            StringExpr::Var(name) => Ok(self.atom(&names.num(name))),
            StringExpr::Concat(left, right) => {
                let left = self.string_expr(left, names)?;
                let right = self.string_expr(right, names)?;
                Ok(self.paren(self.binary(left, Kind::PlusToken, right)))
            }
            StringExpr::Index { name, index } => {
                let object = self.static_node(name);
                let index = self.static_node(index);
                Ok(self.element(object, index))
            }
            StringExpr::ArrayIndex { array, index } => {
                let object = self.string_expr(array, names)?;
                let index = self.static_node(index);
                Ok(self.element(object, index))
            }
            StringExpr::Method { object, method, args } => {
                let object = self.string_expr(object, names)?;
                let call = self.call(self.property(object, method), self.args(args, names)?);
                if method == "at" { Ok(self.non_null(call)) } else { Ok(call) }
            }
        }
    }

    fn num_expr(&self, expression: &NumExpr, names: &JsNames) -> Result<P<Node>, String> {
        match expression {
            NumExpr::Await(value) => {
                Ok(self.paren(self.factory.new_await_expression(self.num_expr(value, names)?)))
            }
            NumExpr::Decimal(text) => Ok(self.number(text)),
            NumExpr::Const(value) => {
                if let Some(magnitude) = value.to_string().strip_prefix('-') {
                    Ok(self.paren(self.neg(self.number(magnitude))))
                } else {
                    Ok(self.number(&value.to_string()))
                }
            }
            NumExpr::Var(name) => Ok(self.atom(&names.num(name))),
            NumExpr::Add(left, right) => {
                let left = self.num_expr(left, names)?;
                let right = self.num_expr(right, names)?;
                Ok(self.paren(self.binary(left, Kind::PlusToken, right)))
            }
            NumExpr::Sub(left, right) => {
                let left = self.num_expr(left, names)?;
                let right = self.num_expr(right, names)?;
                Ok(self.paren(self.binary(left, Kind::MinusToken, right)))
            }
            NumExpr::Mul(left, right) => {
                let left = self.num_expr(left, names)?;
                let right = self.num_expr(right, names)?;
                Ok(self.paren(self.binary(left, Kind::AsteriskToken, right)))
            }
            NumExpr::Div { left, right, .. } => {
                let left = self.num_expr(left, names)?;
                let right = self.num_expr(right, names)?;
                if names.ieee {
                    return Ok(self.paren(self.binary(left, Kind::SlashToken, right)));
                }
                Ok(self.call(self.callee(&names.div_helper), vec![left, right]))
            }
            NumExpr::Neg(value) => Ok(self.paren(self.neg(self.num_expr(value, names)?))),
            NumExpr::Call { name, args, .. } => {
                let call =
                    self.call(self.callee(&self.emission_name(name)), self.args(args, names)?);
                if name.rsplit_once('.').map(|(_, method)| method) == Some("codePointAt") {
                    Ok(self.non_null(call))
                } else {
                    Ok(call)
                }
            }
            NumExpr::Index { name, index } => {
                let object = self.static_node(name);
                let index = self.static_node(index);
                Ok(self.element(object, index))
            }
            NumExpr::DynamicIndex { name, index, .. } => {
                let object = self.static_node(name);
                let index = self.num_expr(index, names)?;
                Ok(self.element(object, index))
            }
            NumExpr::Length { name } => Ok(self.property(self.static_node(name), "length")),
            NumExpr::StringLength(value) => {
                Ok(self.property(self.string_expr(value, names)?, "length"))
            }
            NumExpr::StringMethod { object, method, args } => {
                let object = self.string_expr(object, names)?;
                let call = self.call(self.property(object, method), self.args(args, names)?);
                if method == "codePointAt" { Ok(self.non_null(call)) } else { Ok(call) }
            }
            NumExpr::Ite { cond, then_value, else_value } => {
                let condition = self.bool_expr(cond, names)?;
                let then_value = self.num_expr(then_value, names)?;
                let else_value = self.num_expr(else_value, names)?;
                Ok(self.paren(self.factory.new_conditional_expression(
                    condition,
                    self.token(Kind::QuestionToken),
                    then_value,
                    self.token(Kind::ColonToken),
                    else_value,
                )))
            }
        }
    }

    fn bool_expr(&self, expression: &BoolExpr, names: &JsNames) -> Result<P<Node>, String> {
        match expression {
            BoolExpr::Await(value) => {
                Ok(self.paren(self.factory.new_await_expression(self.bool_expr(value, names)?)))
            }
            BoolExpr::True => Ok(self.factory.new_keyword_expression(Kind::TrueKeyword)),
            BoolExpr::False => Ok(self.factory.new_keyword_expression(Kind::FalseKeyword)),
            BoolExpr::Var(name) => Ok(self.atom(&names.bool(name))),
            BoolExpr::Not(value) => Ok(self.paren(self.not(self.bool_expr(value, names)?))),
            BoolExpr::And(left, right) => {
                let left = self.bool_expr(left, names)?;
                let right = self.bool_expr(right, names)?;
                Ok(self.paren(self.binary(left, Kind::AmpersandAmpersandToken, right)))
            }
            BoolExpr::Or(left, right) => {
                let left = self.bool_expr(left, names)?;
                let right = self.bool_expr(right, names)?;
                Ok(self.paren(self.binary(left, Kind::BarBarToken, right)))
            }
            BoolExpr::Implies(left, right) => {
                let left = self.not(self.bool_expr(left, names)?);
                let right = self.bool_expr(right, names)?;
                Ok(self.paren(self.binary(left, Kind::BarBarToken, right)))
            }
            BoolExpr::Iff(left, right) => {
                let left = self.as_type(self.bool_expr(left, names)?, Type::Boolean);
                let right = self.as_type(self.bool_expr(right, names)?, Type::Boolean);
                Ok(self.paren(self.binary(left, Kind::EqualsEqualsEqualsToken, right)))
            }
            BoolExpr::Compare(operator, left, right) => {
                let left = self.as_type(self.num_expr(left, names)?, Type::Number);
                let right = self.as_type(self.num_expr(right, names)?, Type::Number);
                let operator = match operator {
                    CmpOp::Eq => Kind::EqualsEqualsEqualsToken,
                    CmpOp::Ne => Kind::ExclamationEqualsEqualsToken,
                    CmpOp::Lt => Kind::LessThanToken,
                    CmpOp::Le => Kind::LessThanEqualsToken,
                    CmpOp::Gt => Kind::GreaterThanToken,
                    CmpOp::Ge => Kind::GreaterThanEqualsToken,
                };
                Ok(self.paren(self.binary(left, operator, right)))
            }
            BoolExpr::StringEq { left, right } => {
                let left = self.as_type(self.string_expr(left, names)?, Type::String);
                let right = self.as_type(self.string_expr(right, names)?, Type::String);
                Ok(self.paren(self.binary(left, Kind::EqualsEqualsEqualsToken, right)))
            }
            BoolExpr::Ite { cond, then_value, else_value } => {
                let condition = self.bool_expr(cond, names)?;
                let then_value = self.bool_expr(then_value, names)?;
                let else_value = self.bool_expr(else_value, names)?;
                Ok(self.paren(self.factory.new_conditional_expression(
                    condition,
                    self.token(Kind::QuestionToken),
                    then_value,
                    self.token(Kind::ColonToken),
                    else_value,
                )))
            }
            BoolExpr::StringMethod { object, method, args } => {
                let object = self.string_expr(object, names)?;
                Ok(self.call(self.property(object, method), self.args(args, names)?))
            }
            BoolExpr::Call { name, args, .. } => {
                Ok(self.call(self.callee(&self.emission_name(name)), self.args(args, names)?))
            }
            BoolExpr::ArrayIndex { name, index } => {
                let object = self.static_node(name);
                let index = self.static_node(index);
                Ok(self.element(object, index))
            }
            BoolExpr::DynamicIndex { name, index, .. } => {
                let object = self.static_node(name);
                let index = self.num_expr(index, names)?;
                Ok(self.element(object, index))
            }
        }
    }

    fn expr(&self, expression: &Expr, names: &JsNames) -> Result<P<Node>, String> {
        match expression {
            Expr::Await(value) => {
                Ok(self.paren(self.factory.new_await_expression(self.expr(value, names)?)))
            }
            Expr::Var(name) => Ok(self.atom(&names.num(name))),
            Expr::Num(number) => self.num_expr(number, names),
            Expr::Bool(boolean) => self.bool_expr(boolean, names),
            Expr::Call { name, args, .. } => {
                let call =
                    self.call(self.callee(&self.emission_name(name)), self.args(args, names)?);
                if matches!(
                    name.rsplit_once('.').map(|(_, method)| method),
                    Some("at" | "codePointAt")
                ) {
                    Ok(self.non_null(call))
                } else {
                    Ok(call)
                }
            }
            Expr::Array(elements) => {
                let elements = elements
                    .iter()
                    .map(|element| self.expr(element, names))
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(self.factory.new_array_literal_expression(self.list(elements), false))
            }
            Expr::BoolArray(elements) => {
                let elements = elements
                    .iter()
                    .map(|element| self.expr(element, names))
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(self.factory.new_array_literal_expression(self.list(elements), false))
            }
            Expr::StringArray(elements) => {
                let elements = elements
                    .iter()
                    .map(|element| self.string_expr(element, names))
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(self.factory.new_array_literal_expression(self.list(elements), false))
            }
            Expr::String(value) => Ok(self.string(value)),
            Expr::StringValue(expression) => self.string_expr(expression, names),
            Expr::StringConcat { left, right } => {
                let left = self.string_expr(left, names)?;
                let right = self.string_expr(right, names)?;
                Ok(self.paren(self.binary(left, Kind::PlusToken, right)))
            }
            Expr::StringSplit { object, separator, limit } => {
                let object = self.string_expr(object, names)?;
                let mut args = vec![self.string_expr(separator, names)?];
                if let Some(limit) = limit {
                    args.push(self.num_expr(limit, names)?);
                }
                Ok(self.call(self.property(object, "split"), args))
            }
            Expr::StringArrayIndex { array, index } => {
                let array = self.expr(array, names)?;
                let index = self.static_node(index);
                Ok(self.element(array, index))
            }
            Expr::Index { name, index } => {
                let object = self.static_node(name);
                let index = self.static_node(index);
                Ok(self.element(object, index))
            }
            Expr::DynamicError(expression) => Ok(self.factory.new_new_expression(
                self.id("Error"),
                None,
                Some(self.list(vec![self.string_expr(expression, names)?])),
            )),
            Expr::Error(message) => Ok(self.factory.new_new_expression(
                self.id("Error"),
                None,
                Some(self.list(vec![self.string(message)])),
            )),
            Expr::Record(fields) => {
                let properties = fields
                    .iter()
                    .map(|(name, value)| {
                        Ok(self.factory.new_property_assignment(
                            None,
                            self.id(name),
                            None,
                            None,
                            self.expr(value, names)?,
                        ))
                    })
                    .collect::<Result<Vec<_>, String>>()?;
                Ok(self.factory.new_object_literal_expression(self.list(properties), true))
            }
            Expr::Field { name, field } => {
                let object = self.id(name);
                Ok(self.property(object, field))
            }
        }
    }

    fn statement(
        &self,
        statement: &Stmt,
        function: &Function,
        code_names: &JsNames,
        contract_names: &JsNames,
        flow: &mut EmitFlow,
    ) -> Result<P<Node>, String> {
        match statement {
            Stmt::Let { name, ty, value } => {
                Ok(self.let_statement(false, name, *ty, self.expr(value, code_names)?))
            }
            Stmt::Assign { name, value } => {
                Ok(self.assign_statement(self.id(name), self.expr(value, code_names)?))
            }
            Stmt::AssignIndex { name, index, value } => {
                let target = self.element(self.static_node(name), self.static_node(index));
                Ok(self.assign_statement(target, self.expr(value, code_names)?))
            }
            Stmt::AssignDynamicIndex { name, index, value, .. } => {
                let target =
                    self.element(self.static_node(name), self.num_expr(index, code_names)?);
                Ok(self.assign_statement(target, self.expr(value, code_names)?))
            }
            Stmt::ArrayCopy { source, destination, ty } => {
                let spread = self.factory.new_spread_element(self.static_node(source));
                let array =
                    self.factory.new_array_literal_expression(self.list(vec![spread]), false);
                Ok(self.let_statement(false, destination, Some(*ty), array))
            }
            Stmt::ArrayPush { name, value, destination } => {
                let call = self.call(
                    self.property(self.static_node(name), "push"),
                    vec![self.expr(value, code_names)?],
                );
                if let Some(destination) = destination {
                    Ok(self.let_statement(false, destination, None, call))
                } else {
                    Ok(self.expr_statement(call))
                }
            }
            Stmt::ArrayPop { name, destination, .. } => {
                let call = self.call(self.property(self.static_node(name), "pop"), Vec::new());
                let call = self.non_null(call);
                if let Some(destination) = destination {
                    Ok(self.let_statement(false, destination, None, call))
                } else {
                    Ok(self.expr_statement(call))
                }
            }
            Stmt::If { cond, then_branch, else_branch } => {
                let then_statement =
                    self.statements(then_branch, function, code_names, contract_names, flow)?;
                let else_statement = if else_branch.is_empty() {
                    None
                } else {
                    Some(self.statements(
                        else_branch,
                        function,
                        code_names,
                        contract_names,
                        flow,
                    )?)
                };
                Ok(self.factory.new_if_statement(
                    self.bool_expr(cond, code_names)?,
                    then_statement,
                    else_statement,
                ))
            }
            Stmt::While { cond, decreases, invariant_clauses, first_var, body, .. } => {
                let invariant = invariant_clauses
                    .iter()
                    .map(|(clause, _)| clause.clone())
                    .reduce(BoolExpr::and);
                let condition = self.bool_expr(cond, code_names)?;
                let runtime_condition = if let Some(first_var) = first_var {
                    self.paren(self.binary(self.id(first_var), Kind::BarBarToken, condition))
                } else {
                    condition
                };
                let has_checks = invariant.is_some() || decreases.is_some() || has_jump(body);
                if has_checks {
                    let mut statements = Vec::new();
                    if let Some(invariant) = &invariant {
                        statements.push(self.if_throw(
                            self.bool_expr(invariant, code_names)?,
                            &format!("loop invariant failed at entry in {}", function.name),
                        ));
                    }
                    flow.loops += 1;
                    let id = flow.loops;
                    let loop_label = flow.names.fresh(&format!("__tsrs_loop_{id}"));
                    let continue_label = flow.names.fresh(&format!("__tsrs_continue_{id}"));
                    let measure_name = flow.names.fresh(&format!("__tsrs_measure_{id}"));
                    let next_measure_name = flow.names.fresh(&format!("__tsrs_next_measure_{id}"));
                    let previous_loop = flow.loop_ctx.replace(LoopContext {
                        loop_label: Some(loop_label.clone()),
                        continue_label: Some(continue_label.clone()),
                    });
                    if let Some(previous) = &previous_loop {
                        flow.enclosing.push(previous.clone());
                    }
                    let mut body_statements = Vec::new();
                    if let Some(decreases) = decreases {
                        statements.push(self.let_statement(
                            false,
                            &measure_name,
                            Some(Type::Number),
                            self.num_expr(decreases, code_names)?,
                        ));
                        let checks = if function.arithmetic == crate::ir::Arithmetic::Kernel {
                            &mut statements
                        } else {
                            &mut body_statements
                        };
                        checks.push(self.if_throw(
                            self.binary(
                                self.id(&measure_name),
                                Kind::GreaterThanEqualsToken,
                                self.number("0"),
                            ),
                            &format!("loop measure was negative at entry in {}", function.name),
                        ));
                    }

                    let body_nodes =
                        self.statements(body, function, code_names, contract_names, flow)?;
                    body_statements.push(self.factory.new_labeled_statement(
                        self.id(&continue_label),
                        if body_nodes.kind() == Kind::Block {
                            body_nodes
                        } else {
                            self.block(vec![body_nodes])
                        },
                    ));
                    if let Some(invariant) = &invariant {
                        body_statements.push(self.if_throw(
                            self.bool_expr(invariant, code_names)?,
                            &format!("loop invariant failed after iteration in {}", function.name),
                        ));
                    }
                    if let Some(decreases) = decreases {
                        body_statements.push(self.let_statement(
                            true,
                            &next_measure_name,
                            Some(Type::Number),
                            self.num_expr(decreases, code_names)?,
                        ));
                        if function.arithmetic != crate::ir::Arithmetic::Ieee754 {
                            body_statements.push(self.if_throw(
                                self.binary(
                                    self.id(&next_measure_name),
                                    Kind::LessThanEqualsToken,
                                    self.binary(
                                        self.id(&measure_name),
                                        Kind::MinusToken,
                                        self.number("1"),
                                    ),
                                ),
                                &format!("loop measure did not decrease in {}", function.name),
                            ));
                        }
                        body_statements.push(self.if_throw(
                            self.binary(
                                self.id(&next_measure_name),
                                Kind::LessThanToken,
                                self.id(&measure_name),
                            ),
                            &format!("loop measure did not strictly decrease in {}", function.name),
                        ));
                        if function.arithmetic == crate::ir::Arithmetic::Kernel {
                            body_statements.push(self.if_throw(
                                self.binary(
                                    self.id(&next_measure_name),
                                    Kind::GreaterThanEqualsToken,
                                    self.number("0"),
                                ),
                                &format!("loop measure became negative in {}", function.name),
                            ));
                        }
                        body_statements.push(
                            self.assign_statement(
                                self.id(&measure_name),
                                self.id(&next_measure_name),
                            ),
                        );
                    }
                    let loop_statement = self.factory.new_labeled_statement(
                        self.id(&loop_label),
                        self.factory
                            .new_while_statement(runtime_condition, self.block(body_statements)),
                    );
                    statements.push(loop_statement);
                    if let Some(invariant) = &invariant {
                        statements.push(self.if_throw(
                            self.bool_expr(invariant, code_names)?,
                            &format!("loop invariant failed at exit in {}", function.name),
                        ));
                    }
                    if previous_loop.is_some() {
                        flow.enclosing.pop();
                    }
                    flow.loop_ctx = previous_loop;
                    Ok(self.block(statements))
                } else {
                    let previous_loop = flow
                        .loop_ctx
                        .replace(LoopContext { loop_label: None, continue_label: None });
                    let body = self.statements(body, function, code_names, contract_names, flow)?;
                    let loop_statement = self.factory.new_while_statement(runtime_condition, body);
                    flow.loop_ctx = previous_loop;
                    Ok(loop_statement)
                }
            }
            Stmt::ForOfVar { name, iterable, is_await, done, skip, body } => {
                let initializer = self.factory.new_variable_declaration_list(
                    self.list(vec![self.factory.new_variable_declaration(
                        self.id(name),
                        None,
                        None,
                        None,
                    )]),
                    NodeFlags::Let,
                );
                let previous_loop =
                    flow.loop_ctx.replace(LoopContext { loop_label: None, continue_label: None });
                let mut statements = vec![
                    self.factory.new_if_statement(
                        self.id(done),
                        self.factory.new_break_statement(None),
                        None,
                    ),
                    self.assign_statement(
                        self.id(skip),
                        self.factory.new_keyword_expression(Kind::FalseKeyword),
                    ),
                ];
                statements.extend(
                    match self.statements(body, function, code_names, contract_names, flow)? {
                        node if node.kind() == Kind::Block => {
                            node.as_block().statements().nodes().to_vec()
                        }
                        node => vec![node],
                    },
                );
                flow.loop_ctx = previous_loop;
                Ok(self.factory.new_for_in_or_of_statement(
                    Kind::ForOfStatement,
                    is_await.then(|| self.token(Kind::AwaitKeyword)),
                    initializer,
                    self.static_node(iterable),
                    self.block(statements),
                ))
            }
            Stmt::Return(Some(expression), _) => {
                if function.ensures.is_empty() {
                    Ok(self.factory.new_return_statement(Some(self.expr(expression, code_names)?)))
                } else {
                    let result_name = contract_names.num("result");
                    let mut statements = vec![self.let_statement(
                        true,
                        &result_name,
                        None,
                        self.expr(expression, code_names)?,
                    )];
                    for ensures in &function.ensures {
                        statements.push(self.if_throw(
                            self.bool_expr(ensures, contract_names)?,
                            &format!("postcondition failed in {}", function.name),
                        ));
                    }
                    statements.push(self.factory.new_return_statement(Some(self.id(&result_name))));
                    Ok(self.block(statements))
                }
            }
            Stmt::Return(None, _) => Ok(self.factory.new_return_statement(None)),
            Stmt::Throw(expression) => {
                Ok(self.factory.new_throw_statement(self.expr(expression, code_names)?))
            }
            Stmt::Try { try_block, catch_param, catch_block, finally_block } => {
                let try_statement =
                    self.statements(try_block, function, code_names, contract_names, flow)?;
                let catch_clause = if let Some(block) = catch_block {
                    let variable = catch_param.as_ref().map(|name| {
                        self.factory.new_variable_declaration(
                            self.id(name),
                            None,
                            Some(self.factory.new_keyword_type_node(Kind::AnyKeyword)),
                            None,
                        )
                    });
                    let block =
                        self.statements(block, function, code_names, contract_names, flow)?;
                    Some(self.factory.new_catch_clause(variable, block))
                } else {
                    None
                };
                let finally_block = if finally_block.is_empty() {
                    None
                } else {
                    Some(self.statements(
                        finally_block,
                        function,
                        code_names,
                        contract_names,
                        flow,
                    )?)
                };
                Ok(self.factory.new_try_statement(try_statement, catch_clause, finally_block))
            }
            Stmt::Assert(formula, _) => Ok(self.if_throw(
                self.bool_expr(formula, code_names)?,
                &format!("assertion failed in {}", function.name),
            )),
            Stmt::Assume(formula, _) => {
                let formula_node = self.bool_expr(formula, code_names)?;
                let (text, _) = tsrs_printer::print_and_position_node(
                    &self.factory,
                    formula_node,
                    None,
                    "\n",
                    2,
                    None,
                );
                let empty = self.factory.new_not_emitted_statement();
                self.emit_context.add_synthetic_leading_comment(
                    empty,
                    Kind::SingleLineCommentTrivia,
                    alloc_str(&format!(" assume: {text}")),
                    true,
                );
                Ok(empty)
            }
            Stmt::Expr(expression) => Ok(self.expr_statement(self.expr(expression, code_names)?)),
            Stmt::Jump { depth, breaking } => {
                let target = flow
                    .enclosing
                    .iter()
                    .rev()
                    .nth(depth.checked_sub(1).ok_or("invalid jump depth")?)
                    .ok_or("missing jump target")?;
                let label = if *breaking { &target.loop_label } else { &target.continue_label };
                Ok(self.factory.new_break_statement(Some(
                    self.id(label.as_deref().ok_or("unlabeled jump target")?),
                )))
            }
            Stmt::Break => {
                let label = flow
                    .loop_ctx
                    .as_ref()
                    .and_then(|context| context.loop_label.as_ref())
                    .map(|label| self.id(label));
                Ok(self.factory.new_break_statement(label))
            }
            Stmt::Continue => {
                let label = flow
                    .loop_ctx
                    .as_ref()
                    .and_then(|context| context.continue_label.as_ref())
                    .map(|label| self.id(label));
                if let Some(label) = label {
                    Ok(self.factory.new_break_statement(Some(label)))
                } else {
                    Ok(self.factory.new_continue_statement(None))
                }
            }
            Stmt::Block(statements) => {
                self.statements(statements, function, code_names, contract_names, flow)
            }
        }
    }

    fn statements(
        &self,
        statements: &[Stmt],
        function: &Function,
        code_names: &JsNames,
        contract_names: &JsNames,
        flow: &mut EmitFlow,
    ) -> Result<P<Node>, String> {
        let mut nodes = Vec::with_capacity(statements.len());
        for statement in statements {
            nodes.push(self.statement(statement, function, code_names, contract_names, flow)?);
        }
        Ok(self.block(nodes))
    }

    #[expect(clippy::too_many_arguments, reason = "mirrors the typed emitter context")]
    fn function_impl(
        &self,
        function: &Function,
        name: &str,
        exported: bool,
        default: bool,
        div_helper: &str,
        program_names: &BTreeSet<String>,
        boundary_checks: bool,
    ) -> Result<Vec<P<Node>>, String> {
        let code_names = JsNames::for_code(function, div_helper);
        let contract_names = JsNames::for_contract(function, div_helper, program_names);
        let params = function
            .params
            .iter()
            .map(|param| {
                self.factory.new_parameter_declaration(
                    None,
                    None,
                    self.id(&param.name),
                    None,
                    Some(ts_type(&self.factory, param.ty)),
                    param.default.as_ref().map(|default| self.scalar_literal(default)),
                )
            })
            .collect::<Vec<_>>();
        let return_type = if function.is_async {
            self.factory.new_type_reference_node(
                self.id("Promise"),
                Some(self.list(vec![ts_type(&self.factory, function.return_type)])),
            )
        } else {
            ts_type(&self.factory, function.return_type)
        };
        let mut modifiers = Vec::new();
        if default {
            modifiers.push(self.factory.new_modifier(Kind::ExportKeyword));
            modifiers.push(self.factory.new_modifier(Kind::DefaultKeyword));
        } else if exported {
            modifiers.push(self.factory.new_modifier(Kind::ExportKeyword));
        }
        if function.is_async {
            modifiers.push(self.factory.new_modifier(Kind::AsyncKeyword));
        }
        let modifiers = (!modifiers.is_empty()).then(|| self.factory.new_modifier_list(modifiers));
        let mut body_statements = Vec::new();
        if boundary_checks {
            for param in &function.params {
                let old_name = contract_names.num(&format!("old({})", param.name));
                body_statements.push(self.let_statement(
                    true,
                    &old_name,
                    None,
                    self.id(&param.name),
                ));
            }
            for requires in &function.requires {
                body_statements.push(self.if_throw(
                    self.bool_expr(requires, &contract_names)?,
                    &format!("precondition failed in {}", function.name),
                ));
            }
        }
        let mut flow = EmitFlow::new(function, &code_names, &contract_names, program_names);
        for statement in &function.body {
            body_statements.push(self.statement(
                statement,
                function,
                &code_names,
                &contract_names,
                &mut flow,
            )?);
        }
        let body = self.block(body_statements);
        Ok(vec![self.factory.new_function_declaration(
            modifiers,
            None,
            Some(self.id(name)),
            None,
            Some(self.list(params)),
            Some(return_type),
            None,
            Some(body),
        )])
    }

    fn wrapper(
        &self,
        function: &Function,
        impl_name: &str,
        div_helper: &str,
        program_names: &BTreeSet<String>,
    ) -> Result<Vec<P<Node>>, String> {
        let contract_names = JsNames::for_contract(function, div_helper, program_names);
        let params = function
            .params
            .iter()
            .enumerate()
            .map(|(index, param)| {
                // A runtime wrapper forwards opaque inputs without enumerating
                // properties or triggering any traps during contract setup.
                let ty = if param.ty == Type::Record {
                    let query = self.factory.new_type_query_node(self.id(impl_name), None);
                    let params = self.factory.new_type_reference_node(
                        self.id("Parameters"),
                        Some(self.list(vec![query])),
                    );
                    self.factory.new_indexed_access_type_node(
                        params,
                        self.factory.new_literal_type_node(self.number(&index.to_string())),
                    )
                } else {
                    ts_type(&self.factory, param.ty)
                };
                self.factory.new_parameter_declaration(
                    None,
                    None,
                    self.id(&param.name),
                    None,
                    Some(ty),
                    param.default.as_ref().map(|default| self.scalar_literal(default)),
                )
            })
            .collect::<Vec<_>>();
        let return_type = if function.is_async {
            self.factory.new_type_reference_node(
                self.id("Promise"),
                Some(self.list(vec![ts_type(&self.factory, function.return_type)])),
            )
        } else {
            ts_type(&self.factory, function.return_type)
        };
        let mut modifiers = Vec::new();
        if function.default {
            modifiers.push(self.factory.new_modifier(Kind::ExportKeyword));
            modifiers.push(self.factory.new_modifier(Kind::DefaultKeyword));
        } else if function.exported {
            modifiers.push(self.factory.new_modifier(Kind::ExportKeyword));
        }
        if function.is_async {
            modifiers.push(self.factory.new_modifier(Kind::AsyncKeyword));
        }
        let modifiers = (!modifiers.is_empty()).then(|| self.factory.new_modifier_list(modifiers));
        let mut body_statements = Vec::new();
        for param in &function.params {
            let old_name = contract_names.num(&format!("old({})", param.name));
            body_statements.push(self.let_statement(true, &old_name, None, self.id(&param.name)));
        }
        for requires in &function.requires {
            body_statements.push(self.if_throw(
                self.bool_expr(requires, &contract_names)?,
                &format!("precondition failed in {}", function.name),
            ));
        }
        let args = function.params.iter().map(|param| self.id(&param.name)).collect::<Vec<_>>();
        let call = self.call(self.id(impl_name), args);
        let call = if function.is_async { self.factory.new_await_expression(call) } else { call };
        let result_name = contract_names.num("result");
        if function.signals.is_empty() {
            body_statements.push(self.let_statement(true, &result_name, None, call));
        } else {
            body_statements.push(self.factory.new_variable_statement(
                None,
                self.factory.new_variable_declaration_list(
                    self.list(vec![self.factory.new_variable_declaration(
                        self.id(&result_name),
                        None,
                        Some(ts_type(&self.factory, function.return_type)),
                        None,
                    )]),
                    NodeFlags::Let,
                ),
            ));
            let attempt = self.block(vec![self.assign_statement(self.id(&result_name), call)]);
            let variable = self.factory.new_variable_declaration(
                self.id("exception"),
                None,
                Some(self.factory.new_keyword_type_node(Kind::AnyKeyword)),
                None,
            );
            let mut handler = Vec::new();
            for (formula, _) in &function.signals {
                handler.push(self.if_throw(
                    self.bool_expr(formula, &contract_names)?,
                    &format!("exceptional postcondition failed in {}", function.name),
                ));
            }
            handler.push(self.factory.new_throw_statement(self.id("exception")));
            let catch = self.factory.new_catch_clause(Some(variable), self.block(handler));
            body_statements.push(self.factory.new_try_statement(attempt, Some(catch), None));
        }
        for ensures in &function.ensures {
            body_statements.push(self.if_throw(
                self.bool_expr(ensures, &contract_names)?,
                &format!("postcondition failed in {}", function.name),
            ));
        }
        body_statements.push(self.factory.new_return_statement(Some(self.id(&result_name))));
        let body = self.block(body_statements);
        Ok(vec![self.factory.new_function_declaration(
            modifiers,
            None,
            Some(self.id(&self.emission_name(&function.name))),
            None,
            Some(self.list(params)),
            Some(return_type),
            None,
            Some(body),
        )])
    }
}

fn has_jump(body: &[Stmt]) -> bool {
    body.iter().any(|stmt| match stmt {
        Stmt::Jump { .. } => true,
        Stmt::Block(body) | Stmt::While { body, .. } | Stmt::ForOfVar { body, .. } => {
            has_jump(body)
        }
        Stmt::If { then_branch, else_branch, .. } => has_jump(then_branch) || has_jump(else_branch),
        Stmt::Try { try_block, catch_block, finally_block, .. } => {
            has_jump(try_block)
                || catch_block.as_deref().is_some_and(has_jump)
                || has_jump(finally_block)
        }
        _ => false,
    })
}

#[derive(Clone)]
struct LoopContext {
    loop_label: Option<String>,
    continue_label: Option<String>,
}

struct EmitFlow {
    names: NameAllocator,
    loops: usize,
    loop_ctx: Option<LoopContext>,
    enclosing: Vec<LoopContext>,
}

impl EmitFlow {
    fn new(
        function: &Function,
        code_names: &JsNames,
        contract_names: &JsNames,
        program_names: &BTreeSet<String>,
    ) -> EmitFlow {
        let mut names = NameAllocator::new(program_names.clone());
        for name in function_bindings(function) {
            names.reserve(&name);
        }
        names.reserve(&code_names.div_helper);
        for name in code_names
            .nums
            .values()
            .chain(code_names.bools.values())
            .chain(contract_names.nums.values())
            .chain(contract_names.bools.values())
        {
            names.reserve(name);
        }
        EmitFlow { names, loops: 0, loop_ctx: None, enclosing: Vec::new() }
    }
}

fn is_supported_string_method(name: &str) -> bool {
    let Some((object, method)) = name.rsplit_once('.') else {
        return false;
    };
    !object.is_empty()
        && object != "Math"
        && matches!(
            method,
            "charAt"
                | "at"
                | "startsWith"
                | "endsWith"
                | "includes"
                | "indexOf"
                | "lastIndexOf"
                | "toUpperCase"
                | "toLowerCase"
                | "trim"
                | "trimStart"
                | "trimEnd"
                | "substring"
                | "slice"
                | "substr"
                | "repeat"
                | "concat"
                | "replace"
                | "replaceAll"
                | "split"
                | "padStart"
                | "padEnd"
                | "charCodeAt"
                | "codePointAt"
                | "localeCompare"
                | "normalize"
                | "trimLeft"
                | "trimRight"
                | "toString"
                | "valueOf"
        )
}

fn validate_calls(program: &Program) -> Result<(), String> {
    for function in &program.functions {
        for name in collect_calls(&function.body) {
            if !matches!(
                name.as_str(),
                "Math.abs"
                    | "Math.min"
                    | "Math.max"
                    | "Math.floor"
                    | "Math.ceil"
                    | "Math.round"
                    | "Math.sign"
                    | "Math.trunc"
                    | "Math.sqrt"
                    | "Math.cbrt"
                    | "Math.exp"
                    | "Math.sin"
                    | "Math.cos"
                    | "Math.log"
                    | "Math.log2"
                    | "Math.log10"
                    | "Math.log1p"
                    | "Math.atan"
                    | "Math.asin"
                    | "Math.acos"
                    | "Math.atan2"
                    | "Math.hypot"
                    | "Number.isNaN"
                    | "Number.isFinite"
                    | "Object.is"
            ) && !is_supported_string_method(&name)
                && !program.functions.iter().any(|candidate| candidate.name == name)
            {
                return Err(format!("call to unknown function {name}"));
            }
        }
    }
    Ok(())
}

fn emit_div_helper(emitter: &AstEmitter, div_helper: &str) -> P<Node> {
    let params = vec![
        emitter.factory.new_parameter_declaration(
            None,
            None,
            emitter.id("a"),
            None,
            Some(ts_type(&emitter.factory, Type::Number)),
            None,
        ),
        emitter.factory.new_parameter_declaration(
            None,
            None,
            emitter.id("b"),
            None,
            Some(ts_type(&emitter.factory, Type::Number)),
            None,
        ),
    ];
    let body = emitter.block(vec![
        emitter.factory.new_if_statement(
            emitter.binary(emitter.id("b"), Kind::EqualsEqualsEqualsToken, emitter.number("0")),
            emitter.throw_error("division by zero"),
            None,
        ),
        emitter.factory.new_return_statement(Some(emitter.binary(
            emitter.id("a"),
            Kind::SlashToken,
            emitter.id("b"),
        ))),
    ]);
    emitter.factory.new_function_declaration(
        None,
        None,
        Some(emitter.id(div_helper)),
        None,
        Some(emitter.list(params)),
        Some(ts_type(&emitter.factory, Type::Number)),
        None,
        Some(body),
    )
}

/// Emit instrumented TypeScript using synthetic AST nodes and the standard
/// printer.
pub fn emit_ts(program: &Program) -> Result<String, String> {
    emit_ts_inner(program, None)
}

/// Emit a flattened project bundle with entry exports appended as AST export
/// declarations.
pub fn emit_ts_with_exports(
    program: &Program,
    exports: &BTreeMap<String, String>,
) -> Result<String, String> {
    emit_ts_inner(program, Some(exports))
}

fn emit_ts_inner(
    program: &Program,
    exports: Option<&BTreeMap<String, String>>,
) -> Result<String, String> {
    if program.functions.iter().any(|f| f.arithmetic == crate::ir::Arithmetic::Collections) {
        return Err(
            "symbolic collections require static verification, use normal TypeScript emission"
                .to_owned(),
        );
    }
    validate_calls(program)?;
    let function_names: BTreeSet<String> =
        program.functions.iter().map(|function| function.name.clone()).collect();
    let mut rename_targets = BTreeSet::new();
    for function in &program.functions {
        let locals = function_bindings(function);
        for call in collect_calls(&function.body) {
            if function_names.contains(&call) && locals.contains(&call) {
                rename_targets.insert(call);
            }
        }
    }
    let mut used_names = program_identifiers(program);
    for function in &program.functions {
        used_names.extend(function_bindings(function));
    }
    let mut emission_allocator = NameAllocator::new(used_names);
    let mut emission_names = BTreeMap::new();
    for function in &program.functions {
        let emitted = if rename_targets.contains(&function.name) {
            emission_allocator.fresh(&function.name)
        } else {
            function.name.clone()
        };
        emission_names.insert(function.name.clone(), emitted);
    }
    let emitter = AstEmitter::new(emission_names.clone());
    let mut program_names = program_identifiers(program);
    program_names.extend(emission_names.values().cloned());
    let mut allocator = NameAllocator::new(program_names.clone());
    let div_helper = allocator.fresh("__div");
    let mut impl_names = BTreeMap::new();
    for function in &program.functions {
        if !function.ensures.is_empty() || !function.signals.is_empty() {
            let emitted =
                emission_names.get(&function.name).map_or(function.name.as_str(), String::as_str);
            let impl_name = allocator.fresh(&format!("__tsrs_impl_{emitted}"));
            impl_names.insert(function.name.clone(), impl_name);
        }
    }
    let mut statements = vec![emit_div_helper(&emitter, &div_helper)];
    emitter.emit_context.add_synthetic_leading_comment(
        statements[0],
        Kind::SingleLineCommentTrivia,
        " Generated by tsrs --proof --proof-emit-js",
        true,
    );
    for function in &program.functions {
        if function.return_type == Type::Void && !function.ensures.is_empty() {
            return Err(format!("ensures on void function {} cannot be emitted", function.name));
        }
        if function.ensures.is_empty() && function.signals.is_empty() {
            let emitted =
                emission_names.get(&function.name).map_or(function.name.as_str(), String::as_str);
            statements.extend(emitter.function_impl(
                function,
                emitted,
                function.exported,
                function.default,
                &div_helper,
                &program_names,
                true,
            )?);
        } else {
            let impl_name = impl_names
                .get(&function.name)
                .ok_or_else(|| format!("missing helper name for function {}", function.name))?;
            let mut inner = function.clone();
            inner.exported = false;
            inner.default = false;
            inner.requires.clear();
            inner.ensures.clear();
            statements.extend(emitter.function_impl(
                &inner,
                impl_name,
                false,
                false,
                &div_helper,
                &program_names,
                false,
            )?);
            statements.extend(emitter.wrapper(function, impl_name, &div_helper, &program_names)?);
        }
    }
    if let Some(exports) = exports {
        let mut named_specifiers = Vec::new();
        let mut default_export = None;
        for (public_name, canonical) in exports {
            let emitted =
                emission_names.get(canonical).cloned().unwrap_or_else(|| canonical.clone());
            if public_name == "default" {
                default_export = Some(emitted);
            } else {
                named_specifiers.push(emitter.factory.new_export_specifier(
                    false,
                    Some(emitter.id(&emitted)),
                    emitter.id(public_name),
                ));
            }
        }
        if !named_specifiers.is_empty() || exports.is_empty() {
            let named = emitter.factory.new_named_exports(emitter.list(named_specifiers));
            let declaration =
                emitter.factory.new_export_declaration(None, false, Some(named), None, None);
            statements.push(declaration);
        }
        if let Some(emitted) = default_export {
            statements.push(emitter.factory.new_export_assignment(
                None,
                false,
                None,
                emitter.id(&emitted),
            ));
        }
    }
    Ok(print_statements(&emitter, statements))
}

// Keep all original implementations, including their iterator methods, native
// promises and scheduling. Generate separate checked entry points so that
// internal calls never introduce an extra async wrapper.
pub fn runtime_wrappers(file: P<SourceFile>) -> Result<String, String> {
    let emitter = AstEmitter::new(BTreeMap::new());
    let mut names = crate::lower::collect_identifiers(file);
    let hash = crate::lower::source_hash(file.text());
    let mut statements = Vec::new();
    for &node in file.statements.nodes() {
        let annotations = crate::contracts::annotations_for_node(file, node);
        if annotations.is_empty() {
            continue;
        }
        if node.kind() != Kind::FunctionDeclaration
            || node.as_function_declaration().body().is_none()
            || annotations.iter().any(|a| {
                !matches!(
                    a.kind,
                    crate::contracts::AnnotationKind::Requires
                        | crate::contracts::AnnotationKind::Ensures
                        | crate::contracts::AnnotationKind::Signals
                )
            })
        {
            return Err(
                "runtime mode accepts only function @requires, @ensures and @signals".to_owned()
            );
        }
        let mut function = crate::lower::lower_header(node, file, &hash, true)?;
        if !matches!(function.return_type, Type::Number | Type::Boolean | Type::String) {
            return Err("runtime contract entry points require scalar results".to_owned());
        }
        crate::vc::validate_contracts(&function)?;
        let original = function.name.clone();
        let checked = format!("checked_{original}");
        if !names.insert(checked.clone()) || function.params.iter().any(|p| p.name == original) {
            return Err(format!("runtime wrapper name collision for {original}"));
        }
        function.exported = true;
        function.default = false;
        function.arithmetic = crate::ir::Arithmetic::Ieee754;
        function.name = checked;
        statements.extend(emitter.wrapper(&function, &original, "", &names)?);
    }
    if statements.is_empty() {
        return Err("runtime mode needs at least one annotated function".to_owned());
    }
    Ok(print_statements(&emitter, statements))
}

fn print_statements(emitter: &AstEmitter, statements: Vec<P<Node>>) -> String {
    let file_name = "/proof.ts".to_string();
    let parse_options = SourceFileParseOptions {
        file_name: file_name.clone(),
        path: Path::new(file_name),
        external_module_indicator_options: ExternalModuleIndicatorOptions::default(),
    };
    let file: P<SourceFile> = emitter
        .factory
        .new_source_file(
            parse_options,
            "",
            emitter.list(statements),
            emitter.token(Kind::EndOfFile),
        )
        .as_source_file_p();
    let mut printer = new_printer(
        PrinterOptions {
            new_line: NewLineKind::LF,
            never_ascii_escape: true,
            preserve_source_newlines: true,
            terminate_unterminated_literals: true,
            ..Default::default()
        },
        PrintHandlers::default(),
        Some(emitter.emit_context),
    );
    let mut text = printer.emit_source_file(file);
    if !text.ends_with('\n') {
        let _ = writeln!(text);
    }
    text
}
