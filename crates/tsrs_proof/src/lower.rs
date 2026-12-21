//! Lower a small TypeScript subset into [`crate::ir`].
//!
//! The lowering is a trusted front end, just like Rattle's source-to-MIR
//! lowering: proofs are about the IR produced here.

use std::collections::BTreeMap;

use tsrs_ast::{
    ExternalModuleIndicatorOptions, Kind, Node, OuterExpressionKinds, SourceFileParseOptions,
    is_async_function, skip_outer_expressions, skip_type_parentheses,
};
use tsrs_core::tspath::Path;
use tsrs_core::{P, ScriptKind};
use tsrs_parser::parse_source_file;

use crate::contracts::{
    Annotation, AnnotationKind, annotations_before, parse_annotations, parse_formula, parse_num,
};
use crate::ir::{
    BoolExpr, CmpOp, Expr, Function, NumExpr, Param, Program, StaticOperand, Stmt, StringExpr, Type,
};

struct Signature {
    is_async: bool,
    return_type: Type,
}

struct Types<'a> {
    functions: &'a BTreeMap<String, Signature>,
    locals: BTreeMap<String, Type>,
}

/// Parse and lower a TypeScript source file.
pub fn lower_source(file_name: &str, source: &str) -> Result<Program, String> {
    let absolute = if std::path::Path::new(file_name).is_absolute() {
        file_name.to_owned()
    } else {
        let current = std::env::current_dir()
            .map_err(|error| format!("cannot determine current directory: {error}"))?;
        current.join(file_name).to_string_lossy().into_owned()
    };
    let file_name = tsrs_core::tspath::normalize_path(&absolute);
    let options = SourceFileParseOptions {
        file_name: file_name.clone(),
        path: Path::new(file_name.clone()),
        external_module_indicator_options: ExternalModuleIndicatorOptions::default(),
    };
    let kind = tsrs_core::ensure_script_kind_from_file_name(&file_name);
    let kind = if kind == ScriptKind::Unknown { ScriptKind::TS } else { kind };
    let file = parse_source_file(options, source, kind);
    let annotations = parse_annotations(source);
    // Collect signatures first so forward calls obey the same await and typing
    // rules as calls to earlier declarations.
    let mut signatures = BTreeMap::new();
    let mut declarations = Vec::new();
    for statement in file.statements.nodes() {
        if statement.kind() == Kind::FunctionDeclaration {
            let function = lower_header(*statement, source, &annotations)?;
            let signature =
                Signature { is_async: function.is_async, return_type: function.return_type };
            if signatures.insert(function.name.clone(), signature).is_some() {
                return Err(format!("duplicate function {}", function.name));
            }
            declarations.push((*statement, function));
        }
    }
    for statement in file.statements.nodes() {
        validate_await(*statement, &signatures, is_async_function(*statement), false)?;
    }
    let mut functions = Vec::new();
    for (node, mut function) in declarations {
        let Some(body) = node.as_function_declaration().body() else {
            return Err(format!("function {} has no body", function.name));
        };
        let locals = function.params.iter().map(|p| (p.name.clone(), p.ty)).collect();
        let mut types = Types { functions: &signatures, locals };
        collect_variable_types(body, &mut types);
        function.body = lower_block(body, source, &annotations, &types)?;
        functions.push(function);
    }
    Ok(Program { functions })
}

// Check the source tree before lowering erases unary plus, unrolls empty
// loops, or discards other syntax. This also covers trusted and unchecked code.
fn validate_await(
    node: P<Node>,
    functions: &BTreeMap<String, Signature>,
    is_async: bool,
    directly_awaited: bool,
) -> Result<(), String> {
    match node.kind() {
        Kind::AwaitExpression => {
            if !is_async {
                return Err("await is only allowed in async functions".to_owned());
            }
            let operand = skip_outer_expressions(
                node.as_await_expression().expression(),
                OuterExpressionKinds::Parentheses | OuterExpressionKinds::Assertions,
            );
            return validate_await(operand, functions, true, true);
        }
        Kind::ForOfStatement
            if !is_async && node.as_for_in_or_of_statement().await_modifier().is_some() =>
        {
            return Err("for-await-of is only allowed in async functions".to_owned());
        }
        // Outside an async context the parser can read "await (x)" as
        // a call to an identifier and "await -x" as subtraction.
        Kind::Identifier if node.as_identifier().text() == "await" => {
            if is_async {
                return Err("await cannot be an identifier in an async function".to_owned());
            }
            return Err("await is only allowed in async functions".to_owned());
        }
        Kind::CallExpression if !directly_awaited => {
            let callee = node.as_call_expression().expression();
            if callee.kind() == Kind::Identifier {
                let name = callee.as_identifier().text();
                if functions.get(name).is_some_and(|signature| signature.is_async) {
                    return Err(format!("call to async function {name} must be awaited"));
                }
            }
        }
        _ => {}
    }
    let mut result = Ok(());
    node.for_each_child(&mut |child| {
        result = validate_await(child, functions, is_async, false);
        result.is_err()
    });
    result
}

fn lower_header(
    node: P<Node>,
    source: &str,
    annotations: &[Annotation],
) -> Result<Function, String> {
    let declaration = node.as_function_declaration();
    if declaration.asterisk_token().is_some() {
        return Err("generators are not supported".to_owned());
    }
    let is_async = is_async_function(node);
    let name = declaration
        .name()
        .map(|name| name.as_identifier().text().to_owned())
        .ok_or_else(|| "anonymous functions are not supported".to_owned())?;
    let line = line_of(source, first_code_offset(source, node));
    let anns = annotations_before(source, annotations, line);
    let mut requires = Vec::new();
    let mut ensures = Vec::new();
    let mut trusted = false;
    let mut verified = false;
    let mut total = false;
    let mut never_panics = false;
    let mut decreases = None;
    for annotation in &anns {
        match annotation.kind {
            AnnotationKind::Requires => requires.push(parse_formula(&annotation.text)?),
            AnnotationKind::Ensures => ensures.push(parse_formula(&annotation.text)?),
            AnnotationKind::Trusted => trusted = true,
            AnnotationKind::Verified => verified = true,
            AnnotationKind::Total => total = true,
            AnnotationKind::NeverPanics => never_panics = true,
            AnnotationKind::Decreases => {
                if decreases.is_some() {
                    return Err(format!("multiple @decreases annotations on {name}"));
                }
                decreases = Some(parse_num(&annotation.text)?);
            }
            AnnotationKind::Invariant | AnnotationKind::Assert | AnnotationKind::Assume => {}
        }
    }
    let Some(parameters) = declaration.parameters() else {
        return Err(format!("function {name} has no parameter list"));
    };
    let mut params = Vec::new();
    for parameter in parameters.nodes() {
        if parameter.kind() != Kind::Parameter {
            return Err(format!("unsupported parameter in {name}"));
        }
        let parameter = parameter.as_parameter_declaration();
        let parameter_name = parameter.name();
        if parameter_name.kind() != Kind::Identifier {
            return Err(format!("parameter in {name} must be an identifier"));
        }
        let parameter_name = parameter_name.as_identifier().text().to_owned();
        let Some(type_node) = parameter.type_() else {
            return Err(format!("parameter {parameter_name} needs a type annotation"));
        };
        let ty = lower_type(type_node)?;
        params.push(Param { name: parameter_name, ty });
    }
    let Some(type_node) = declaration.type_() else {
        return Err(format!("function {name} needs a return type annotation"));
    };
    let type_node = skip_type_parentheses(type_node);
    let return_type = if is_promise_type(type_node) {
        if !is_async {
            return Err("Promise return types require an async function".to_owned());
        }
        let arguments = type_node.as_type_reference_node().type_arguments();
        let Some([argument]) = arguments.map(|list| list.nodes()) else {
            return Err("Promise requires exactly one type argument".to_owned());
        };
        lower_type(*argument)?
    } else {
        lower_type(type_node)?
    };
    if params.iter().any(|param| matches!(param.ty, Type::NumberArray | Type::StringArray)) {
        return Err(format!("array parameters are not supported in {name}"));
    }
    if matches!(return_type, Type::NumberArray | Type::StringArray) {
        return Err(format!("array return types are not supported in {name}"));
    }
    if params.iter().any(|param| param.ty == Type::String) {
        return Err(format!("string parameters are not supported in {name}"));
    }
    if return_type == Type::String {
        return Err(format!("string return types are not supported in {name}"));
    }
    Ok(Function {
        name,
        is_async,
        params,
        return_type,
        requires,
        ensures,
        decreases,
        body: Vec::new(),
        trusted,
        verified,
        total,
        never_panics,
        line,
    })
}

fn is_promise_type(node: P<Node>) -> bool {
    if node.kind() != Kind::TypeReference {
        return false;
    }
    let name = node.as_type_reference_node().type_name();
    name.kind() == Kind::Identifier && name.as_identifier().text() == "Promise"
}

fn lower_type(node: P<Node>) -> Result<Type, String> {
    match node.kind() {
        Kind::NumberKeyword => Ok(Type::Number),
        Kind::BooleanKeyword => Ok(Type::Boolean),
        Kind::StringKeyword => Ok(Type::String),
        Kind::VoidKeyword => Ok(Type::Void),
        Kind::ArrayType => {
            let array = node.as_array_type_node();
            match array.element_type().kind() {
                Kind::NumberKeyword => Ok(Type::NumberArray),
                Kind::StringKeyword => Ok(Type::StringArray),
                _ => Err("only number[] and string[] array types are supported".to_owned()),
            }
        }
        Kind::ParenthesizedType => lower_type(node.as_parenthesized_type_node().type_()),
        Kind::TypeReference if is_promise_type(node) => {
            Err("Promise<T> is only supported as an async function return type".to_owned())
        }
        other => Err(format!("unsupported type {other:?}")),
    }
}

fn infer_expr_type(node: P<Node>, types: &Types<'_>) -> Option<Type> {
    match node.kind() {
        Kind::AwaitExpression => {
            let operand = node.as_await_expression().expression();
            node_type(operand, types).or_else(|| infer_expr_type(operand, types))
        }
        Kind::NumericLiteral => Some(Type::Number),
        Kind::ElementAccessExpression => {
            let access = node.as_element_access_expression();
            let target = skip_awaits(access.expression()).0;
            if target.kind() == Kind::StringLiteral {
                Some(Type::String)
            } else if target.kind() == Kind::Identifier {
                match types.locals.get(target.as_identifier().text()) {
                    Some(Type::StringArray | Type::String) => Some(Type::String),
                    _ => Some(Type::Number),
                }
            } else if node_type(target, types) == Some(Type::StringArray) {
                Some(Type::String)
            } else {
                Some(Type::Number)
            }
        }
        Kind::StringLiteral => Some(Type::String),
        Kind::TrueKeyword | Kind::FalseKeyword => Some(Type::Boolean),
        Kind::ParenthesizedExpression => {
            infer_expr_type(node.as_parenthesized_expression().expression(), types)
        }
        Kind::PrefixUnaryExpression => {
            let unary = node.as_prefix_unary_expression();
            match unary.operator() {
                Kind::MinusToken | Kind::PlusToken => Some(Type::Number),
                Kind::ExclamationToken => Some(Type::Boolean),
                _ => None,
            }
        }
        Kind::BinaryExpression => {
            let binary = node.as_binary_expression();
            match binary.operator_token().kind() {
                Kind::PlusToken => {
                    let left_type = node_type(binary.left(), types);
                    let right_type = node_type(binary.right(), types);
                    if (left_type == Some(Type::String) || right_type == Some(Type::String))
                        && lower_string_expr(binary.left(), types).is_some()
                        && lower_string_expr(binary.right(), types).is_some()
                    {
                        Some(Type::String)
                    } else {
                        Some(Type::Number)
                    }
                }
                Kind::MinusToken | Kind::AsteriskToken | Kind::SlashToken => Some(Type::Number),
                Kind::LessThanToken
                | Kind::LessThanEqualsToken
                | Kind::GreaterThanToken
                | Kind::GreaterThanEqualsToken
                | Kind::EqualsEqualsToken
                | Kind::ExclamationEqualsToken
                | Kind::EqualsEqualsEqualsToken
                | Kind::ExclamationEqualsEqualsToken
                | Kind::AmpersandAmpersandToken
                | Kind::BarBarToken => Some(Type::Boolean),
                _ => None,
            }
        }
        Kind::ConditionalExpression => {
            let conditional = node.as_conditional_expression();
            let then_type = infer_expr_type(conditional.when_true(), types)?;
            let else_type = infer_expr_type(conditional.when_false(), types)?;
            if then_type == else_type { Some(then_type) } else { None }
        }
        Kind::AsExpression => infer_expr_type(node.as_as_expression().expression(), types),
        Kind::SatisfiesExpression => {
            infer_expr_type(node.as_satisfies_expression().expression(), types)
        }
        Kind::NonNullExpression => {
            infer_expr_type(node.as_non_null_expression().expression(), types)
        }
        Kind::TypeAssertionExpression => {
            infer_expr_type(node.as_type_assertion().expression(), types)
        }
        Kind::ArrayLiteralExpression => {
            let literal = node.as_array_literal_expression();
            let elements = literal.elements().nodes();
            if is_string_array_literal(elements, types) {
                Some(Type::StringArray)
            } else {
                Some(Type::NumberArray)
            }
        }
        Kind::CallExpression => {
            let call = node.as_call_expression();
            let callee = call.expression();
            if callee.kind() == Kind::PropertyAccessExpression {
                let access = callee.as_property_access_expression();
                let object = access.expression();
                let property = access.name();
                if property.kind() == Kind::Identifier
                    && property.as_identifier().text() == "split"
                    && node_type(object, types) == Some(Type::String)
                {
                    return Some(Type::StringArray);
                }
            }
            None
        }
        Kind::PropertyAccessExpression => {
            let access = node.as_property_access_expression();
            if access.expression().kind() == Kind::Identifier
                && access.name().kind() == Kind::Identifier
            {
                let object = access.expression().as_identifier().text();
                let property = access.name().as_identifier().text();
                if property == "length"
                    || (object == "Math"
                        && matches!(
                            property,
                            "PI" | "E" | "SQRT2" | "SQRT1_2" | "LN2" | "LN10" | "LOG2E" | "LOG10E"
                        ))
                {
                    return Some(Type::Number);
                }
            }
            None
        }
        _ => None,
    }
}

fn lower_block(
    node: P<Node>,
    source: &str,
    annotations: &[Annotation],
    types: &Types<'_>,
) -> Result<Vec<Stmt>, String> {
    if node.kind() != Kind::Block {
        return Err("expected a block".to_owned());
    }
    let block = node.as_block();
    let mut statements = Vec::new();
    for statement in block.statements().nodes() {
        statements.extend(lower_stmt(*statement, source, annotations, types)?);
    }
    Ok(statements)
}

fn lower_branch(
    node: P<Node>,
    source: &str,
    annotations: &[Annotation],
    types: &Types<'_>,
) -> Result<Vec<Stmt>, String> {
    if node.kind() == Kind::Block {
        lower_block(node, source, annotations, types)
    } else {
        lower_stmt(node, source, annotations, types)
    }
}

fn lower_stmt(
    node: P<Node>,
    source: &str,
    annotations: &[Annotation],
    types: &Types<'_>,
) -> Result<Vec<Stmt>, String> {
    let line = line_of(source, first_code_offset(source, node));
    let anns = annotations_before(source, annotations, line);
    let mut prefix = Vec::new();
    for annotation in &anns {
        match annotation.kind {
            AnnotationKind::Assert => prefix.push(Stmt::Assert(parse_formula(&annotation.text)?)),
            AnnotationKind::Assume => prefix.push(Stmt::Assume(parse_formula(&annotation.text)?)),
            _ => {}
        }
    }
    let mut statements = match node.kind() {
        Kind::VariableStatement => lower_variable_statement(node, types)?,
        Kind::ExpressionStatement => lower_expression_statement(node, types)?,
        Kind::IfStatement => {
            let statement = node.as_if_statement();
            let cond = lower_bool_expr(statement.expression(), types)?;
            let then_branch = lower_branch(statement.then_statement(), source, annotations, types)?;
            let else_branch = match statement.else_statement() {
                Some(else_statement) => lower_branch(else_statement, source, annotations, types)?,
                None => Vec::new(),
            };
            vec![Stmt::If { cond, then_branch, else_branch }]
        }
        Kind::WhileStatement => {
            let statement = node.as_while_statement();
            let cond = lower_bool_expr(statement.expression(), types)?;
            let body = lower_branch(statement.statement(), source, annotations, types)?;
            let (invariant, decreases) = lower_loop_annotations(&anns)?;
            vec![Stmt::While { cond, invariant, decreases, body }]
        }
        Kind::ForStatement => lower_for_statement(node, source, annotations, &anns, types)?,
        Kind::DoStatement => lower_do_statement(node, source, annotations, &anns, line, types)?,
        Kind::SwitchStatement => lower_switch_statement(node, source, annotations, types)?,
        Kind::ReturnStatement => vec![match node.as_return_statement().expression() {
            Some(expression) => {
                lower_value_statement(expression, types, |value| Stmt::Return(Some(value)))?
            }
            None => Stmt::Return(None),
        }],
        Kind::ThrowStatement => {
            let statement = node.as_throw_statement();
            let expression = lower_expr(statement.expression(), types)?;
            vec![Stmt::Throw(expression)]
        }
        Kind::TryStatement => {
            let statement = node.as_try_statement();
            let try_block = lower_block(statement.try_block(), source, annotations, types)?;
            let (catch_param, catch_block) = match statement.catch_clause() {
                Some(catch_clause) => {
                    let catch_clause = catch_clause.as_catch_clause();
                    let catch_param = match catch_clause.variable_declaration() {
                        Some(declaration) => {
                            let declaration = declaration.as_variable_declaration();
                            if let Some(ty) = declaration.type_()
                                && is_promise_type(skip_type_parentheses(ty))
                            {
                                return Err(
                                    "Promise<T> is not supported in catch bindings".to_owned()
                                );
                            }
                            Some(declaration.name().as_identifier().text().to_owned())
                        }
                        None => None,
                    };
                    let catch_block =
                        lower_block(catch_clause.block(), source, annotations, types)?;
                    (catch_param, Some(catch_block))
                }
                None => (None, None),
            };
            let finally_block = match statement.finally_block() {
                Some(block) => lower_block(block, source, annotations, types)?,
                None => Vec::new(),
            };
            if catch_block.is_none() && finally_block.is_empty() {
                return Err("try without catch or finally is not supported".to_owned());
            }
            vec![Stmt::Try { try_block, catch_param, catch_block, finally_block }]
        }
        Kind::Block => vec![Stmt::Block(lower_block(node, source, annotations, types)?)],
        Kind::EmptyStatement
        | Kind::MissingDeclaration
        | Kind::DebuggerStatement
        | Kind::NotEmittedStatement
        | Kind::TypeAliasDeclaration
        | Kind::InterfaceDeclaration
        | Kind::ImportDeclaration
        | Kind::ExportDeclaration
        | Kind::ExportAssignment
        | Kind::NamespaceExportDeclaration => Vec::new(),
        Kind::ForInStatement => {
            return Err("for-in loops are not supported; use for or while".to_owned());
        }
        Kind::ForOfStatement => lower_for_of_statement(node, source, annotations, &anns, types)?,
        Kind::BreakStatement => vec![Stmt::Break],
        Kind::ContinueStatement => vec![Stmt::Continue],
        Kind::WithStatement | Kind::LabeledStatement => {
            return Err(format!("unsupported statement {:?}", node.kind()));
        }
        Kind::FunctionDeclaration
        | Kind::ClassDeclaration
        | Kind::EnumDeclaration
        | Kind::ModuleDeclaration => {
            return Err("nested declarations are not supported".to_owned());
        }
        other => return Err(format!("unsupported statement {other:?}")),
    };
    prefix.append(&mut statements);
    Ok(prefix)
}

fn lower_variable_statement(node: P<Node>, types: &Types<'_>) -> Result<Vec<Stmt>, String> {
    let statement = node.as_variable_statement();
    lower_variable_declaration_list(statement.declaration_list(), types)
}

fn lower_variable_declaration_list(node: P<Node>, types: &Types<'_>) -> Result<Vec<Stmt>, String> {
    let list = node.as_variable_declaration_list();
    let mut statements = Vec::new();
    for declaration in list.declarations().nodes() {
        let declaration = declaration.as_variable_declaration();
        let name_node = declaration.name();
        if name_node.kind() != Kind::Identifier {
            return Err("destructuring declarations are not supported".to_owned());
        }
        let name = name_node.as_identifier().text().to_owned();
        let Some(initializer) = declaration.initializer() else {
            return Err(format!("variable {name} needs an initializer"));
        };
        let ty = match declaration.type_() {
            Some(type_node) => Some(lower_type(type_node)?),
            None => None,
        };
        let initializer_kind = skip_awaits(initializer).0.kind();
        if initializer_kind == Kind::ConditionalExpression {
            let ty = match ty {
                Some(ty) => ty,
                None => infer_expr_type(initializer, types).ok_or_else(|| {
                    format!(
                        "conditional initializer for {name} needs a type annotation or branches with known types"
                    )
                })?,
            };
            let default = match ty {
                Type::Number => Expr::Num(NumExpr::Const(0)),
                Type::Boolean => Expr::Bool(BoolExpr::False),
                Type::String => Expr::String(String::new()),
                Type::NumberArray | Type::StringArray => {
                    return Err(format!(
                        "conditional initializer for {name} cannot have array type"
                    ));
                }
                Type::Void => {
                    return Err(format!(
                        "conditional initializer for {name} cannot have type void"
                    ));
                }
            };
            statements.push(Stmt::Let { name: name.clone(), ty: Some(ty), value: default });
            statements.push(lower_value_statement(initializer, types, |value| Stmt::Assign {
                name: name.clone(),
                value,
            })?);
            continue;
        }
        if ty == Some(Type::NumberArray) && initializer_kind != Kind::ArrayLiteralExpression {
            return Err(format!("array initializer for {name} must be an array literal"));
        }
        if ty == Some(Type::StringArray)
            && !matches!(initializer_kind, Kind::ArrayLiteralExpression | Kind::CallExpression)
        {
            return Err(format!(
                "string array initializer for {name} must be an array literal or split call"
            ));
        }
        let value = lower_expr(initializer, types)?;
        statements.push(Stmt::Let { name, ty, value });
    }
    Ok(statements)
}

// A top-level conditional is represented by branches in the IR. An outer
// await applies once to the selected value, after evaluating the condition.
fn lower_value_statement(
    node: P<Node>,
    types: &Types<'_>,
    statement: impl Fn(Expr) -> Stmt,
) -> Result<Stmt, String> {
    let (inner, awaits) = skip_awaits(node);
    if inner.kind() != Kind::ConditionalExpression {
        return Ok(statement(lower_expr(node, types)?));
    }
    let conditional = inner.as_conditional_expression();
    let branch = |expression| -> Result<Vec<Stmt>, String> {
        let mut value = lower_expr(expression, types)?;
        for _ in 0..awaits {
            value = Expr::Await(Box::new(value));
        }
        Ok(vec![statement(value)])
    };
    Ok(Stmt::If {
        cond: lower_bool_expr(conditional.condition(), types)?,
        then_branch: branch(conditional.when_true())?,
        else_branch: branch(conditional.when_false())?,
    })
}

fn lower_expression_statement(node: P<Node>, types: &Types<'_>) -> Result<Vec<Stmt>, String> {
    let expression = node.as_expression_statement().expression();
    lower_expression_node(expression, types)
}

fn lower_expression_node(expression: P<Node>, types: &Types<'_>) -> Result<Vec<Stmt>, String> {
    let expression = if expression.kind() == Kind::ParenthesizedExpression {
        expression.as_parenthesized_expression().expression()
    } else {
        expression
    };
    if expression.kind() == Kind::BinaryExpression {
        let binary = expression.as_binary_expression();
        let operator = binary.operator_token().kind();
        if operator == Kind::EqualsToken {
            let left = binary.left();
            if left.kind() == Kind::Identifier {
                let name = left.as_identifier().text().to_owned();
                return Ok(vec![lower_value_statement(binary.right(), types, |value| {
                    Stmt::Assign { name: name.clone(), value }
                })?]);
            }
            if left.kind() == Kind::ElementAccessExpression {
                let access = left.as_element_access_expression();
                let Some(name) = local_operand(access.expression()) else {
                    return Err("array assignment target must be an identifier".to_owned());
                };
                let index = array_index(access.argument_expression())?;
                return Ok(vec![lower_value_statement(binary.right(), types, |value| {
                    Stmt::AssignIndex { name: name.clone(), index, value }
                })?]);
            }
            return Err("assignment target must be an identifier or array element".to_owned());
        }
        if matches!(
            operator,
            Kind::PlusEqualsToken
                | Kind::MinusEqualsToken
                | Kind::AsteriskEqualsToken
                | Kind::SlashEqualsToken
        ) {
            let left = binary.left();
            if left.kind() != Kind::Identifier {
                return Err("compound assignment target must be an identifier".to_owned());
            }
            let name = left.as_identifier().text().to_owned();
            let right = lower_num_expr(binary.right(), types)?;
            let current = NumExpr::Var(name.clone());
            let value = match operator {
                Kind::PlusEqualsToken => NumExpr::add(current, right),
                Kind::MinusEqualsToken => NumExpr::sub(current, right),
                Kind::AsteriskEqualsToken => NumExpr::mul(current, right),
                Kind::SlashEqualsToken => NumExpr::div(current, right),
                _ => return Err("unsupported compound assignment".to_owned()),
            };
            return Ok(vec![Stmt::Assign { name, value: Expr::Num(value) }]);
        }
    }
    if expression.kind() == Kind::PrefixUnaryExpression {
        let unary = expression.as_prefix_unary_expression();
        if matches!(unary.operator(), Kind::PlusPlusToken | Kind::MinusMinusToken) {
            let operand = unary.operand();
            if operand.kind() != Kind::Identifier {
                return Err("increment/decrement target must be an identifier".to_owned());
            }
            let name = operand.as_identifier().text().to_owned();
            let current = NumExpr::Var(name.clone());
            let value = match unary.operator() {
                Kind::PlusPlusToken => NumExpr::add(current, NumExpr::Const(1)),
                Kind::MinusMinusToken => NumExpr::sub(current, NumExpr::Const(1)),
                other => return Err(format!("unsupported prefix operator {other:?}")),
            };
            return Ok(vec![Stmt::Assign { name, value: Expr::Num(value) }]);
        }
    }
    if expression.kind() == Kind::PostfixUnaryExpression {
        let postfix = expression.as_postfix_unary_expression();
        let operand = postfix.operand();
        if operand.kind() != Kind::Identifier {
            return Err("increment/decrement target must be an identifier".to_owned());
        }
        let name = operand.as_identifier().text().to_owned();
        let current = NumExpr::Var(name.clone());
        let value = match postfix.operator() {
            Kind::PlusPlusToken => NumExpr::add(current, NumExpr::Const(1)),
            Kind::MinusMinusToken => NumExpr::sub(current, NumExpr::Const(1)),
            other => return Err(format!("unsupported postfix operator {other:?}")),
        };
        return Ok(vec![Stmt::Assign { name, value: Expr::Num(value) }]);
    }
    if expression.kind() == Kind::ConditionalExpression {
        let conditional = expression.as_conditional_expression();
        let cond = lower_bool_expr(conditional.condition(), types)?;
        let then_branch = lower_expression_node(conditional.when_true(), types)?;
        let else_branch = lower_expression_node(conditional.when_false(), types)?;
        return Ok(vec![Stmt::If { cond, then_branch, else_branch }]);
    }
    Ok(vec![lower_value_statement(expression, types, Stmt::Expr)?])
}

fn lower_for_statement(
    node: P<Node>,
    source: &str,
    annotations: &[Annotation],
    anns: &[Annotation],
    types: &Types<'_>,
) -> Result<Vec<Stmt>, String> {
    let statement = node.as_for_statement();
    let mut init = Vec::new();
    if let Some(initializer) = statement.initializer() {
        if initializer.kind() == Kind::VariableDeclarationList {
            init.extend(lower_variable_declaration_list(initializer, types)?);
        } else {
            init.extend(lower_expression_node(initializer, types)?);
        }
    }
    let cond = match statement.condition() {
        Some(condition) => lower_bool_expr(condition, types)?,
        None => BoolExpr::True,
    };
    let incrementor = match statement.incrementor() {
        Some(incrementor) => lower_expression_node(incrementor, types)?,
        None => Vec::new(),
    };
    let mut body = lower_branch(statement.statement(), source, annotations, types)?;
    if !incrementor.is_empty() {
        rewrite_continue(&mut body, &incrementor, 0);
        body.extend(incrementor);
    }
    let (invariant, decreases) = lower_loop_annotations(anns)?;
    init.push(Stmt::While { cond, invariant, decreases, body });
    Ok(vec![Stmt::Block(init)])
}

fn lower_for_of_statement(
    node: P<Node>,
    source: &str,
    annotations: &[Annotation],
    anns: &[Annotation],
    types: &Types<'_>,
) -> Result<Vec<Stmt>, String> {
    let statement = node.as_for_in_or_of_statement();
    let is_await = statement.await_modifier().is_some();
    if anns.iter().any(|annotation| {
        matches!(annotation.kind, AnnotationKind::Invariant | AnnotationKind::Decreases)
    }) {
        return Err("loop annotations on for-of are not supported".to_owned());
    }
    let initializer = statement.initializer();
    if initializer.kind() != Kind::VariableDeclarationList {
        return Err("for-of initializer must be a variable declaration".to_owned());
    }
    let list = initializer.as_variable_declaration_list();
    let declarations = list.declarations().nodes();
    if declarations.len() != 1 {
        return Err("for-of must declare exactly one variable".to_owned());
    }
    let declaration = declarations[0].as_variable_declaration();
    let name_node = declaration.name();
    if name_node.kind() != Kind::Identifier {
        return Err("for-of loop variable must be an identifier".to_owned());
    }
    let name = name_node.as_identifier().text().to_owned();
    let (iterable, mut iterable_awaits) = skip_awaits(statement.expression());
    let mut elements = Vec::new();
    let mut element_type: Option<Type> = None;
    let mut variable_iterable: Option<String> = None;
    if iterable.kind() == Kind::ArrayLiteralExpression {
        let literal = iterable.as_array_literal_expression();
        for element in literal.elements().nodes() {
            let element = lower_expr(*element, types)?;
            let ty = match expr_type(&element, types) {
                Some(ty) => ty,
                None if matches!(element, Expr::Call { .. }) => Type::Number,
                None => return Err("for-of array elements must be numbers or strings".to_owned()),
            };
            if !matches!(ty, Type::Number | Type::String) {
                return Err("for-of array elements must be numbers or strings".to_owned());
            }
            if let Some(existing) = element_type {
                if existing != ty {
                    return Err("for-of array elements must be numbers or strings".to_owned());
                }
            } else {
                element_type = Some(ty);
            }
            elements.push(element);
        }
    } else if iterable.kind() == Kind::StringLiteral {
        let value =
            string_literal_value(iterable).ok_or_else(|| "invalid string literal".to_owned())?;
        for ch in value.chars() {
            elements.push(Expr::String(ch.to_string()));
        }
        element_type = Some(Type::String);
    } else if iterable.kind() == Kind::Identifier {
        let iterable_name = iterable.as_identifier().text().to_owned();
        let ty = match types.locals.get(&iterable_name) {
            Some(Type::NumberArray) => Type::Number,
            Some(Type::StringArray | Type::String) => Type::String,
            _ => {
                return Err(
                    "for-of iterable must be an array literal, array variable or string variable"
                        .to_owned(),
                );
            }
        };
        element_type = Some(ty);
        variable_iterable = Some(iterable_name);
    } else {
        return Err("for-of iterable must be an array literal, array variable or string variable"
            .to_owned());
    }
    let element_type = element_type.unwrap_or(Type::Number);
    if let Some(type_node) = declaration.type_() {
        let ty = lower_type(type_node)?;
        if ty != element_type {
            return Err(match element_type {
                Type::String => "for-of loop variable must be a string".to_owned(),
                _ => "for-of loop variable must be a number".to_owned(),
            });
        }
    }
    let user_body = lower_branch(statement.statement(), source, annotations, types)?;
    let offset = first_code_offset(source, node);
    let done_name = format!("__tsrs_forof_done_{offset}");
    let skip_name = format!("__tsrs_forof_skip_{offset}");
    let mut statements = vec![
        Stmt::Let { name: done_name.clone(), ty: None, value: Expr::Bool(BoolExpr::False) },
        Stmt::Let { name: skip_name.clone(), ty: None, value: Expr::Bool(BoolExpr::False) },
    ];
    // An explicitly awaited literal needs one await on the entire value,
    // even for an empty literal. Reuse variable iteration for this case.
    if variable_iterable.is_none() && iterable_awaits > 0 {
        let temp = format!("__tsrs_forof_iterable_{offset}");
        statements.push(Stmt::Let {
            name: temp.clone(),
            ty: None,
            value: lower_expr(statement.expression(), types)?,
        });
        variable_iterable = Some(temp);
        iterable_awaits = 0;
    }
    if let Some(iterable_name) = variable_iterable {
        if matches!(types.locals.get(&iterable_name), Some(Type::NumberArray | Type::StringArray))
            && contains_assign_index(&user_body, &iterable_name)
        {
            return Err(format!(
                "assignment to an element of {iterable_name} inside for-of over {iterable_name} is not supported"
            ));
        }
        let body = rewrite_for_of_control(&user_body, &done_name, &skip_name, 0);
        statements.push(Stmt::ForOfVar {
            is_await,
            name,
            iterable: StaticOperand { value: iterable_name, awaits: iterable_awaits },
            done: done_name,
            skip: skip_name,
            body,
        });
    } else {
        // Array literals evaluate every element before the first iteration.
        // A break or return must not skip a later call's proof obligations.
        for (index, element) in elements.iter_mut().enumerate() {
            if !matches!(element, Expr::Num(NumExpr::Const(_)) | Expr::String(_)) {
                let temp = format!("__tsrs_forof_value_{offset}_{index}");
                let value = std::mem::replace(element, Expr::Var(temp.clone()));
                statements.push(Stmt::Let { name: temp, ty: Some(element_type), value });
            }
        }
        for element in elements {
            let mut then_branch = vec![
                Stmt::Assign { name: skip_name.clone(), value: Expr::Bool(BoolExpr::False) },
                Stmt::Let { name: name.clone(), ty: None, value: element },
            ];
            then_branch.extend(rewrite_for_of_control(&user_body, &done_name, &skip_name, 0));
            statements.push(Stmt::If {
                cond: BoolExpr::not(BoolExpr::Var(done_name.clone())),
                then_branch,
                else_branch: Vec::new(),
            });
        }
    }
    Ok(statements)
}

fn contains_assign_index(stmts: &[Stmt], name: &str) -> bool {
    stmts.iter().any(|stmt| match stmt {
        Stmt::AssignIndex { name: target, .. } => target.value == name,
        Stmt::If { then_branch, else_branch, .. } => {
            contains_assign_index(then_branch, name) || contains_assign_index(else_branch, name)
        }
        Stmt::While { body, .. } | Stmt::ForOfVar { body, .. } => contains_assign_index(body, name),
        Stmt::Try { try_block, catch_block, finally_block, .. } => {
            contains_assign_index(try_block, name)
                || catch_block.as_ref().is_some_and(|block| contains_assign_index(block, name))
                || contains_assign_index(finally_block, name)
        }
        Stmt::Block(stmts) => contains_assign_index(stmts, name),
        _ => false,
    })
}

fn rewrite_for_of_control(
    stmts: &[Stmt],
    done_name: &str,
    skip_name: &str,
    loop_depth: usize,
) -> Vec<Stmt> {
    let mut rewritten = Vec::new();
    for (index, stmt) in stmts.iter().enumerate() {
        rewritten.push(rewrite_for_of_stmt(stmt, done_name, skip_name, loop_depth));
        if contains_for_of_control(stmt, loop_depth) && index + 1 < stmts.len() {
            let rest =
                rewrite_for_of_control(&stmts[index + 1..], done_name, skip_name, loop_depth);
            let guard = BoolExpr::and(
                BoolExpr::not(BoolExpr::Var(done_name.to_owned())),
                BoolExpr::not(BoolExpr::Var(skip_name.to_owned())),
            );
            rewritten.push(Stmt::If { cond: guard, then_branch: rest, else_branch: Vec::new() });
            break;
        }
    }
    rewritten
}

fn rewrite_for_of_stmt(stmt: &Stmt, done_name: &str, skip_name: &str, loop_depth: usize) -> Stmt {
    match stmt {
        Stmt::Break if loop_depth == 0 => {
            Stmt::Assign { name: done_name.to_owned(), value: Expr::Bool(BoolExpr::True) }
        }
        Stmt::Continue if loop_depth == 0 => {
            Stmt::Assign { name: skip_name.to_owned(), value: Expr::Bool(BoolExpr::True) }
        }
        Stmt::If { cond, then_branch, else_branch } => Stmt::If {
            cond: cond.clone(),
            then_branch: rewrite_for_of_control(then_branch, done_name, skip_name, loop_depth),
            else_branch: rewrite_for_of_control(else_branch, done_name, skip_name, loop_depth),
        },
        Stmt::Block(stmts) => {
            Stmt::Block(rewrite_for_of_control(stmts, done_name, skip_name, loop_depth))
        }
        Stmt::While { cond, invariant, decreases, body } => Stmt::While {
            cond: cond.clone(),
            invariant: invariant.clone(),
            decreases: decreases.clone(),
            body: rewrite_for_of_control(body, done_name, skip_name, loop_depth + 1),
        },
        Stmt::ForOfVar { is_await, name, iterable, done, skip, body } => Stmt::ForOfVar {
            is_await: *is_await,
            name: name.clone(),
            iterable: iterable.clone(),
            done: done.clone(),
            skip: skip.clone(),
            body: rewrite_for_of_control(body, done_name, skip_name, loop_depth + 1),
        },
        Stmt::Try { try_block, catch_param, catch_block, finally_block } => Stmt::Try {
            try_block: rewrite_for_of_control(try_block, done_name, skip_name, loop_depth),
            catch_param: catch_param.clone(),
            catch_block: catch_block
                .as_ref()
                .map(|block| rewrite_for_of_control(block, done_name, skip_name, loop_depth)),
            finally_block: rewrite_for_of_control(finally_block, done_name, skip_name, loop_depth),
        },
        other => other.clone(),
    }
}

fn contains_for_of_control(stmt: &Stmt, loop_depth: usize) -> bool {
    match stmt {
        Stmt::Break | Stmt::Continue => loop_depth == 0,
        Stmt::If { then_branch, else_branch, .. } => {
            then_branch.iter().any(|stmt| contains_for_of_control(stmt, loop_depth))
                || else_branch.iter().any(|stmt| contains_for_of_control(stmt, loop_depth))
        }
        Stmt::Block(stmts) => stmts.iter().any(|stmt| contains_for_of_control(stmt, loop_depth)),
        Stmt::While { body, .. } => {
            body.iter().any(|stmt| contains_for_of_control(stmt, loop_depth + 1))
        }
        Stmt::ForOfVar { body, .. } => {
            body.iter().any(|stmt| contains_for_of_control(stmt, loop_depth + 1))
        }
        Stmt::Try { try_block, catch_block, finally_block, .. } => {
            try_block.iter().any(|stmt| contains_for_of_control(stmt, loop_depth))
                || catch_block.as_ref().is_some_and(|block| {
                    block.iter().any(|stmt| contains_for_of_control(stmt, loop_depth))
                })
                || finally_block.iter().any(|stmt| contains_for_of_control(stmt, loop_depth))
        }
        Stmt::Let { .. }
        | Stmt::Assign { .. }
        | Stmt::AssignIndex { .. }
        | Stmt::Return(_)
        | Stmt::Throw(_)
        | Stmt::Assert(_)
        | Stmt::Assume(_)
        | Stmt::Expr(_) => false,
    }
}

fn lower_do_statement(
    node: P<Node>,
    source: &str,
    annotations: &[Annotation],
    anns: &[Annotation],
    line: u32,
    types: &Types<'_>,
) -> Result<Vec<Stmt>, String> {
    let statement = node.as_do_statement();
    let cond = lower_bool_expr(statement.expression(), types)?;
    let body = lower_branch(statement.statement(), source, annotations, types)?;
    let (invariant, decreases) = lower_loop_annotations(anns)?;
    let first_name = format!("__tsrs_do_first_{line}");
    let init = Stmt::Let { name: first_name.clone(), ty: None, value: Expr::Bool(BoolExpr::True) };
    let while_cond = BoolExpr::or(BoolExpr::Var(first_name.clone()), cond);
    let mut while_body =
        vec![Stmt::Assign { name: first_name, value: Expr::Bool(BoolExpr::False) }];
    while_body.extend(body);
    let while_stmt = Stmt::While { cond: while_cond, invariant, decreases, body: while_body };
    Ok(vec![Stmt::Block(vec![init, while_stmt])])
}

struct SwitchClause {
    condition: Option<BoolExpr>,
    body: Vec<Stmt>,
    terminates: bool,
}

fn lower_switch_statement(
    node: P<Node>,
    source: &str,
    annotations: &[Annotation],
    types: &Types<'_>,
) -> Result<Vec<Stmt>, String> {
    let statement = node.as_switch_statement();
    let switch_expr = lower_expr(statement.expression(), types)?;
    let switch_type = expr_type(&switch_expr, types);
    let case_block = statement.case_block().as_case_block();
    let clauses = case_block.clauses().nodes();
    if clauses.is_empty() {
        return Ok(vec![Stmt::Expr(switch_expr)]);
    }
    let temp_name = format!("__tsrs_switch_{}", first_code_offset(source, node));
    let temp_expr = Expr::Var(temp_name.clone());
    let mut parsed = Vec::new();
    let mut seen_default = false;
    for clause in clauses {
        match clause.kind() {
            Kind::CaseClause => {
                let case_clause = clause.as_case_clause();
                let case_expr = lower_expr(case_clause.expression(), types)?;
                let condition = compare_exprs(temp_expr.clone(), switch_type, case_expr, types)?;
                let statements = lower_statement_list(
                    case_clause.statements().nodes(),
                    source,
                    annotations,
                    types,
                )?;
                let (body, terminates) = if statements.is_empty() {
                    (Vec::new(), false)
                } else {
                    finish_case_body(statements)?
                };
                parsed.push(SwitchClause { condition: Some(condition), body, terminates });
            }
            Kind::DefaultClause => {
                if seen_default {
                    return Err("multiple default clauses are not supported".to_owned());
                }
                seen_default = true;
                let default_clause = clause.as_default_clause();
                let statements = lower_statement_list(
                    default_clause.statements().nodes(),
                    source,
                    annotations,
                    types,
                )?;
                let (body, terminates) = if statements.is_empty() {
                    (Vec::new(), false)
                } else {
                    finish_case_body(statements)?
                };
                parsed.push(SwitchClause { condition: None, body, terminates });
            }
            other => return Err(format!("unsupported switch clause {other:?}")),
        }
    }
    let mut effective_bodies = vec![Vec::new(); parsed.len()];
    let mut next_body = Vec::new();
    for (index, clause) in parsed.iter().enumerate().rev() {
        let mut effective = clause.body.clone();
        if !clause.terminates {
            effective.extend(next_body.clone());
        }
        next_body.clone_from(&effective);
        effective_bodies[index] = effective;
    }
    let mut else_branch = parsed
        .iter()
        .position(|clause| clause.condition.is_none())
        .map_or_else(Vec::new, |index| effective_bodies[index].clone());
    for (index, clause) in parsed.iter().enumerate().rev() {
        if let Some(condition) = &clause.condition {
            let body = effective_bodies[index].clone();
            else_branch =
                vec![Stmt::If { cond: condition.clone(), then_branch: body, else_branch }];
        }
    }
    let mut result = vec![Stmt::Let { name: temp_name, ty: None, value: switch_expr }];
    result.extend(else_branch);
    Ok(result)
}

fn lower_statement_list(
    nodes: &[P<Node>],
    source: &str,
    annotations: &[Annotation],
    types: &Types<'_>,
) -> Result<Vec<Stmt>, String> {
    let mut statements = Vec::new();
    for statement in nodes {
        statements.extend(lower_stmt(*statement, source, annotations, types)?);
    }
    Ok(statements)
}

fn compare_exprs(
    left: Expr,
    left_type: Option<Type>,
    right: Expr,
    types: &Types<'_>,
) -> Result<BoolExpr, String> {
    let right_type = expr_type(&right, types);
    if left_type == Some(Type::Boolean) && right_type == Some(Type::Boolean) {
        return Ok(BoolExpr::iff(expr_to_bool(left)?, expr_to_bool(right)?));
    }
    if right_type == Some(Type::String)
        && let (Some(left_string), Some(right_string)) =
            (expr_to_string_expr(&left), expr_to_string_expr(&right))
    {
        return Ok(BoolExpr::StringEq { left: left_string, right: right_string });
    }
    if let (Ok(left_num), Ok(right_num)) = (expr_to_num(left.clone()), expr_to_num(right.clone())) {
        return Ok(BoolExpr::compare(CmpOp::Eq, left_num, right_num));
    }
    if let (Some(left_string), Some(right_string)) =
        (expr_to_string_expr(&left), expr_to_string_expr(&right))
    {
        return Ok(BoolExpr::StringEq { left: left_string, right: right_string });
    }
    let left_bool = expr_to_bool(left)?;
    let right_bool = expr_to_bool(right)?;
    Ok(BoolExpr::iff(left_bool, right_bool))
}

fn finish_case_body(mut statements: Vec<Stmt>) -> Result<(Vec<Stmt>, bool), String> {
    if statements.is_empty() {
        return Ok((Vec::new(), false));
    }
    if statements[..statements.len() - 1].iter().any(contains_switch_break) {
        return Err("break in the middle of a switch case is not supported".to_owned());
    }
    if matches!(statements.last(), Some(Stmt::Break)) {
        statements.pop();
        return Ok((statements, true));
    }
    if matches!(statements.last(), Some(Stmt::Return(_) | Stmt::Continue)) {
        return Ok((statements, true));
    }
    if statements.last().is_some_and(contains_switch_break) {
        return Err("break inside a nested statement in a switch case is not supported".to_owned());
    }
    Ok((statements, false))
}

fn contains_switch_break(statement: &Stmt) -> bool {
    match statement {
        Stmt::Break => true,
        Stmt::If { then_branch, else_branch, .. } => {
            then_branch.iter().any(contains_switch_break)
                || else_branch.iter().any(contains_switch_break)
        }
        Stmt::Block(statements) => statements.iter().any(contains_switch_break),
        // A `break` inside a nested loop belongs to that loop, not the switch.
        _ => false,
    }
}

fn lower_loop_annotations(
    anns: &[Annotation],
) -> Result<(Option<BoolExpr>, Option<NumExpr>), String> {
    let mut invariant = None;
    let mut decreases = None;
    for annotation in anns {
        match annotation.kind {
            AnnotationKind::Invariant => {
                let formula = parse_formula(&annotation.text)?;
                invariant = Some(match invariant {
                    Some(existing) => BoolExpr::and(existing, formula),
                    None => formula,
                });
            }
            AnnotationKind::Decreases => {
                if decreases.is_some() {
                    return Err("multiple @decreases annotations on a loop".to_owned());
                }
                decreases = Some(parse_num(&annotation.text)?);
            }
            _ => {}
        }
    }
    Ok((invariant, decreases))
}

fn rewrite_continue(stmts: &mut [Stmt], incrementor: &[Stmt], loop_depth: usize) {
    for stmt in stmts {
        match stmt {
            Stmt::Continue if loop_depth == 0 => {
                let mut replacement = incrementor.to_vec();
                replacement.push(Stmt::Continue);
                *stmt = Stmt::Block(replacement);
            }
            Stmt::While { body, .. } => {
                rewrite_continue(body, incrementor, loop_depth + 1);
            }
            Stmt::If { then_branch, else_branch, .. } => {
                rewrite_continue(then_branch, incrementor, loop_depth);
                rewrite_continue(else_branch, incrementor, loop_depth);
            }
            Stmt::Block(body) => {
                rewrite_continue(body, incrementor, loop_depth);
            }
            _ => {}
        }
    }
}

fn skip_awaits(mut node: P<Node>) -> (P<Node>, usize) {
    let mut count = 0;
    loop {
        node = skip_outer_expressions(
            node,
            OuterExpressionKinds::Parentheses | OuterExpressionKinds::Assertions,
        );
        if node.kind() != Kind::AwaitExpression {
            return (node, count);
        }
        count += 1;
        node = node.as_await_expression().expression();
    }
}

fn is_string_array_literal(elements: &[P<Node>], types: &Types<'_>) -> bool {
    !elements.is_empty()
        && elements.iter().all(|element| {
            node_type(*element, types).map_or_else(
                || lower_string_expr(*element, types).is_some(),
                |ty| ty == Type::String,
            )
        })
}

fn lower_expr(node: P<Node>, types: &Types<'_>) -> Result<Expr, String> {
    match node.kind() {
        Kind::AwaitExpression => Ok(Expr::Await(Box::new(lower_expr(
            node.as_await_expression().expression(), types,
        )?))),
        Kind::NumericLiteral => {
            let text = node.as_numeric_literal().text();
            let value =
                text.parse::<i128>().map_err(|_| format!("invalid numeric literal {text}"))?;
            Ok(Expr::Num(NumExpr::Const(value)))
        }
        Kind::StringLiteral => Ok(Expr::String(
            string_literal_value(node).ok_or_else(|| "invalid string literal".to_owned())?,
        )),
        Kind::Identifier => Ok(Expr::Var(node.as_identifier().text().to_owned())),
        Kind::TrueKeyword => Ok(Expr::Bool(BoolExpr::True)),
        Kind::FalseKeyword => Ok(Expr::Bool(BoolExpr::False)),
        Kind::ParenthesizedExpression => {
            lower_expr(node.as_parenthesized_expression().expression(), types)
        }
        Kind::PrefixUnaryExpression => {
            let unary = node.as_prefix_unary_expression();
            let operand = unary.operand();
            match unary.operator() {
                Kind::MinusToken => Ok(Expr::Num(NumExpr::neg(lower_num_expr(operand, types)?))),
                Kind::PlusToken => lower_expr(operand, types),
                Kind::ExclamationToken => {
                    Ok(Expr::Bool(BoolExpr::not(lower_bool_expr(operand, types)?)))
                }
                other => Err(format!("unsupported unary operator {other:?}")),
            }
        }
        Kind::BinaryExpression => lower_binary(node, types),
        Kind::CallExpression => {
            let call = node.as_call_expression();
            let callee = call.expression();
            if callee.kind() == Kind::PropertyAccessExpression {
                let access = callee.as_property_access_expression();
                if access.question_dot_token().is_some() {
                    return Err("optional chaining is not supported".to_owned());
                }
                let object = access.expression();
                let property = access.name();
                if object.kind() != Kind::Identifier && property.kind() == Kind::Identifier {
                    let method = property.as_identifier().text();
                    if is_string_method(method)
                        && let Some(object_expr) = lower_string_expr(object, types)
                    {
                        let mut args = Vec::new();
                        for argument in call.arguments().nodes() {
                            args.push(lower_expr(*argument, types)?);
                        }
                        if method == "split" {
                            if args.len() > 2 {
                                return Err(
                                    "string method split expects 0 to 2 arguments".to_owned()
                                );
                            }
                            let separator = if args.is_empty() {
                                None
                            } else {
                                Some(expr_to_string_expr(&args[0]).ok_or_else(|| {
                                    "string method split expects a string argument".to_owned()
                                })?)
                            };
                            let limit = if args.len() == 2 {
                                Some(expr_to_num(args[1].clone())?)
                            } else {
                                None
                            };
                            return Ok(Expr::StringSplit {
                                object: Box::new(object_expr),
                                separator,
                                limit,
                            });
                        }
                        if is_string_returning_method(method) {
                            return Ok(Expr::StringValue(Box::new(StringExpr::Method {
                                object: Box::new(object_expr),
                                method: method.to_owned(),
                                args,
                            })));
                        }
                        if is_boolean_returning_method(method) {
                            return Ok(Expr::Bool(BoolExpr::StringMethod {
                                object: Box::new(object_expr),
                                method: method.to_owned(),
                                args,
                            }));
                        }
                        if is_number_returning_method(method) {
                            return Ok(Expr::Num(NumExpr::StringMethod {
                                object: Box::new(object_expr),
                                method: method.to_owned(),
                                args,
                            }));
                        }
                        return Err(format!("unsupported string method {method}"));
                    }
                }
            }
            let name = lower_call_name(callee)?;
            let mut args = Vec::new();
            for argument in call.arguments().nodes() {
                args.push(lower_expr(*argument, types)?);
            }
            Ok(Expr::Call { name, args })
        }
        Kind::ArrayLiteralExpression => {
            let literal = node.as_array_literal_expression();
            let nodes = literal.elements().nodes();
            if is_string_array_literal(nodes, types) {
                let mut elements = Vec::new();
                for element in nodes {
                    let Some(string) = lower_string_expr(*element, types) else {
                        return Err("array elements must be numbers or strings".to_owned());
                    };
                    elements.push(string);
                }
                return Ok(Expr::StringArray(elements));
            }
            let mut elements = Vec::new();
            for element in nodes {
                let element = lower_expr(*element, types)?;
                if !matches!(expr_type(&element, types), None | Some(Type::Number)) {
                    return Err("array elements must be numbers".to_owned());
                }
                elements.push(element);
            }
            Ok(Expr::Array(elements))
        }
        Kind::ElementAccessExpression => {
            let access = node.as_element_access_expression();
            let array = access.expression();
            let index = array_index(access.argument_expression())?;
            if let Some(name) = local_operand(array) {
                return Ok(Expr::Index { name, index });
            }
            let array_value = lower_expr(array, types)?;
            if expr_to_string_array_expr(&array_value).is_none() {
                return Err("index access target must be an identifier".to_owned());
            }
            Ok(Expr::StringArrayIndex { array: Box::new(array_value), index })
        }
        Kind::PropertyAccessExpression => {
            let access = node.as_property_access_expression();
            let object = access.expression();
            let property = access.name();
            if object.kind() == Kind::Identifier && property.kind() == Kind::Identifier {
                let object_name = object.as_identifier().text();
                let property_name = property.as_identifier().text();
                if object_name == "Math" {
                    match property_name {
                        "PI" | "E" | "SQRT2" | "SQRT1_2" | "LN2" | "LN10" | "LOG2E"
                        | "LOG10E" => {
                            return Ok(Expr::Num(NumExpr::Var(format!(
                                "Math.{property_name}"
                            ))));
                        }
                        _ => {}
                    }
                }
            }
            if property.kind() == Kind::Identifier
                && property.as_identifier().text() == "length"
            {
                if let Some(name) = local_operand(object) {
                    return Ok(Expr::Num(NumExpr::Length { name }));
                }
                if let Some(string_expr) = lower_string_expr(object, types) {
                    return Ok(Expr::Num(NumExpr::StringLength(Box::new(string_expr))));
                }
            }
            Err(
                "only Math constants and array .length property access are supported".to_owned(),
            )
        }
        Kind::AsExpression => lower_expr(node.as_as_expression().expression(), types),
        Kind::SatisfiesExpression => lower_expr(node.as_satisfies_expression().expression(), types),
        Kind::NonNullExpression => lower_expr(node.as_non_null_expression().expression(), types),
        Kind::TypeAssertionExpression => lower_expr(node.as_type_assertion().expression(), types),
        Kind::ConditionalExpression => Err("conditional expressions are only supported at the top level of a let, assignment, return or expression statement".to_owned()),
        Kind::NewExpression => lower_new_error(node, types),
        other => Err(format!("unsupported expression {other:?}")),
    }
}

fn local_operand(node: P<Node>) -> Option<StaticOperand<String>> {
    let (node, awaits) = skip_awaits(node);
    (node.kind() == Kind::Identifier)
        .then(|| StaticOperand { value: node.as_identifier().text().to_owned(), awaits })
}

fn array_index(node: P<Node>) -> Result<StaticOperand<usize>, String> {
    let (node, awaits) = skip_awaits(node);
    if node.kind() != Kind::NumericLiteral {
        return Err("array index must be a numeric literal".to_owned());
    }
    let text = node.as_numeric_literal().text();
    let value = text
        .parse::<usize>()
        .map_err(|_| "array index must be a non-negative integer".to_owned())?;
    Ok(StaticOperand { value, awaits })
}

fn lower_call_name(callee: P<Node>) -> Result<String, String> {
    if callee.kind() == Kind::Identifier {
        return Ok(callee.as_identifier().text().to_owned());
    }
    if callee.kind() == Kind::PropertyAccessExpression {
        let access = callee.as_property_access_expression();
        if access.question_dot_token().is_some() {
            return Err("optional chaining is not supported".to_owned());
        }
        let object = access.expression();
        let property = access.name();
        if object.kind() != Kind::Identifier || property.kind() != Kind::Identifier {
            return Err(
                "only direct function calls, Math.* and supported string methods are supported"
                    .to_owned(),
            );
        }
        let object_name = object.as_identifier().text();
        let method = property.as_identifier().text();
        if object_name == "Math" {
            if !matches!(
                method,
                "abs"
                    | "min"
                    | "max"
                    | "floor"
                    | "ceil"
                    | "round"
                    | "sign"
                    | "trunc"
                    | "sqrt"
                    | "cbrt"
                    | "exp"
                    | "sin"
                    | "cos"
                    | "log"
                    | "log2"
                    | "log10"
                    | "log1p"
                    | "atan"
                    | "asin"
                    | "acos"
                    | "atan2"
                    | "hypot"
            ) {
                return Err(format!("unsupported Math method {method}"));
            }
            return Ok(format!("Math.{method}"));
        }
        if is_string_method(method) {
            return Ok(format!("{object_name}.{method}"));
        }
        return Err(format!("unsupported method {method} on {object_name}"));
    }
    Err("only direct function calls, Math.* and supported string methods are supported".to_owned())
}

fn is_string_method(method: &str) -> bool {
    matches!(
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

fn is_string_returning_method(method: &str) -> bool {
    matches!(
        method,
        "charAt"
            | "at"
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
            | "padStart"
            | "padEnd"
            | "normalize"
            | "trimLeft"
            | "trimRight"
            | "toString"
            | "valueOf"
    )
}

fn is_boolean_returning_method(method: &str) -> bool {
    matches!(method, "startsWith" | "endsWith" | "includes")
}

fn is_number_returning_method(method: &str) -> bool {
    matches!(method, "indexOf" | "lastIndexOf" | "charCodeAt" | "codePointAt" | "localeCompare")
}

fn lower_new_error(node: P<Node>, types: &Types<'_>) -> Result<Expr, String> {
    let new_expr = node.as_new_expression();
    let constructor = new_expr.expression();
    if constructor.kind() != Kind::Identifier || constructor.as_identifier().text() != "Error" {
        return Err("only new Error(...) is supported".to_owned());
    }
    let message = match new_expr.arguments() {
        None => Expr::Error(String::new()),
        Some(arguments) => {
            let nodes = arguments.nodes();
            if nodes.is_empty() {
                Expr::Error(String::new())
            } else if nodes.len() == 1 {
                if let Some(value) = string_literal_value(nodes[0]) {
                    Expr::Error(value)
                } else if let Some(expression) = lower_string_expr(nodes[0], types) {
                    if let StringExpr::Method { method, .. } = &expression
                        && !is_string_returning_method(method)
                    {
                        return Err("new Error argument must be a string expression".to_owned());
                    }
                    Expr::DynamicError(Box::new(expression))
                } else {
                    return Err("new Error argument must be a string expression".to_owned());
                }
            } else {
                return Err("new Error takes at most one string argument".to_owned());
            }
        }
    };
    Ok(message)
}

fn string_literal_value(node: P<Node>) -> Option<String> {
    if node.kind() != Kind::StringLiteral {
        return None;
    }
    let text = node.as_string_literal().text();
    let trimmed = text
        .strip_prefix('"')
        .and_then(|value| value.strip_suffix('"'))
        .or_else(|| {
            let value = text.strip_prefix('\'')?;
            value.strip_suffix('\'')
        })
        .or_else(|| {
            let value = text.strip_prefix('`')?;
            value.strip_suffix('`')
        })
        .unwrap_or(text);
    Some(trimmed.to_owned())
}

fn lower_binary(node: P<Node>, types: &Types<'_>) -> Result<Expr, String> {
    let binary = node.as_binary_expression();
    let operator = binary.operator_token().kind();
    let left = binary.left();
    let right = binary.right();
    match operator {
        Kind::PlusToken => {
            let left_type = node_type(left, types);
            let right_type = node_type(right, types);
            if (left_type == Some(Type::String) || right_type == Some(Type::String))
                && let (Some(left_string), Some(right_string)) =
                    (lower_string_expr(left, types), lower_string_expr(right, types))
            {
                return Ok(Expr::StringConcat { left: left_string, right: right_string });
            }
            if let (Ok(left_num), Ok(right_num)) =
                (lower_num_expr(left, types), lower_num_expr(right, types))
            {
                return Ok(Expr::Num(NumExpr::add(left_num, right_num)));
            }
            if let (Some(left_string), Some(right_string)) =
                (lower_string_expr(left, types), lower_string_expr(right, types))
            {
                return Ok(Expr::StringConcat { left: left_string, right: right_string });
            }
            Ok(Expr::Num(NumExpr::add(lower_num_expr(left, types)?, lower_num_expr(right, types)?)))
        }
        Kind::MinusToken => {
            Ok(Expr::Num(NumExpr::sub(lower_num_expr(left, types)?, lower_num_expr(right, types)?)))
        }
        Kind::AsteriskToken => {
            Ok(Expr::Num(NumExpr::mul(lower_num_expr(left, types)?, lower_num_expr(right, types)?)))
        }
        Kind::SlashToken => {
            Ok(Expr::Num(NumExpr::div(lower_num_expr(left, types)?, lower_num_expr(right, types)?)))
        }
        Kind::LessThanToken => Ok(Expr::Bool(BoolExpr::compare(
            CmpOp::Lt,
            lower_num_expr(left, types)?,
            lower_num_expr(right, types)?,
        ))),
        Kind::LessThanEqualsToken => Ok(Expr::Bool(BoolExpr::compare(
            CmpOp::Le,
            lower_num_expr(left, types)?,
            lower_num_expr(right, types)?,
        ))),
        Kind::GreaterThanToken => Ok(Expr::Bool(BoolExpr::compare(
            CmpOp::Gt,
            lower_num_expr(left, types)?,
            lower_num_expr(right, types)?,
        ))),
        Kind::GreaterThanEqualsToken => Ok(Expr::Bool(BoolExpr::compare(
            CmpOp::Ge,
            lower_num_expr(left, types)?,
            lower_num_expr(right, types)?,
        ))),
        Kind::EqualsEqualsToken | Kind::EqualsEqualsEqualsToken => {
            lower_equality(left, right, true, types)
        }
        Kind::ExclamationEqualsToken | Kind::ExclamationEqualsEqualsToken => {
            lower_equality(left, right, false, types)
        }
        Kind::AmpersandAmpersandToken => Ok(Expr::Bool(BoolExpr::and(
            lower_bool_expr(left, types)?,
            lower_bool_expr(right, types)?,
        ))),
        Kind::BarBarToken => Ok(Expr::Bool(BoolExpr::or(
            lower_bool_expr(left, types)?,
            lower_bool_expr(right, types)?,
        ))),
        Kind::EqualsToken => Err("assignment is only supported as a statement".to_owned()),
        Kind::PlusEqualsToken
        | Kind::MinusEqualsToken
        | Kind::AsteriskEqualsToken
        | Kind::SlashEqualsToken => {
            Err("compound assignment is only supported as a statement".to_owned())
        }
        other => Err(format!("unsupported binary operator {other:?}")),
    }
}

fn lower_equality(
    left: P<Node>,
    right: P<Node>,
    equal: bool,
    types: &Types<'_>,
) -> Result<Expr, String> {
    let left_type = node_type(left, types);
    let right_type = node_type(right, types);
    if (left_type == Some(Type::String) || right_type == Some(Type::String))
        && let (Some(left_string), Some(right_string)) =
            (lower_string_expr(left, types), lower_string_expr(right, types))
    {
        let equality = BoolExpr::StringEq { left: left_string, right: right_string };
        return Ok(Expr::Bool(if equal { equality } else { BoolExpr::not(equality) }));
    }
    if left_type == Some(Type::Boolean) && right_type == Some(Type::Boolean) {
        let left_bool = lower_bool_expr(left, types)?;
        let right_bool = lower_bool_expr(right, types)?;
        let equality = BoolExpr::iff(left_bool, right_bool);
        return Ok(Expr::Bool(if equal { equality } else { BoolExpr::not(equality) }));
    }
    if let (Ok(left_num), Ok(right_num)) =
        (lower_num_expr(left, types), lower_num_expr(right, types))
    {
        return Ok(Expr::Bool(BoolExpr::compare(
            if equal { CmpOp::Eq } else { CmpOp::Ne },
            left_num,
            right_num,
        )));
    }
    if let (Some(left_string), Some(right_string)) =
        (lower_string_expr(left, types), lower_string_expr(right, types))
    {
        let equality = BoolExpr::StringEq { left: left_string, right: right_string };
        return Ok(Expr::Bool(if equal { equality } else { BoolExpr::not(equality) }));
    }
    let left_bool = lower_bool_expr(left, types)?;
    let right_bool = lower_bool_expr(right, types)?;
    let equality = BoolExpr::iff(left_bool, right_bool);
    Ok(Expr::Bool(if equal { equality } else { BoolExpr::not(equality) }))
}

fn lower_string_expr(node: P<Node>, types: &Types<'_>) -> Option<StringExpr> {
    match node.kind() {
        Kind::AwaitExpression => Some(StringExpr::Await(Box::new(lower_string_expr(
            node.as_await_expression().expression(),
            types,
        )?))),
        Kind::StringLiteral => string_literal_value(node).map(StringExpr::Const),
        Kind::Identifier => Some(StringExpr::Var(node.as_identifier().text().to_owned())),
        Kind::ParenthesizedExpression
        | Kind::AsExpression
        | Kind::NonNullExpression
        | Kind::SatisfiesExpression
        | Kind::TypeAssertionExpression => lower_string_expr(node.expression()?, types),
        Kind::BinaryExpression => {
            let binary = node.as_binary_expression();
            if binary.operator_token().kind() != Kind::PlusToken {
                return None;
            }
            let left = lower_string_expr(binary.left(), types)?;
            let right = lower_string_expr(binary.right(), types)?;
            Some(StringExpr::Concat(Box::new(left), Box::new(right)))
        }
        Kind::ElementAccessExpression => {
            let access = node.as_element_access_expression();
            let target = access.expression();
            let index = array_index(access.argument_expression()).ok()?;
            if let Some(name) = local_operand(target) {
                return Some(StringExpr::Index { name, index });
            }
            let array_expr = lower_string_array_expr(target, types)?;
            Some(StringExpr::ArrayIndex { array: Box::new(array_expr), index })
        }
        Kind::CallExpression => {
            let call = node.as_call_expression();
            let callee = call.expression();
            if callee.kind() != Kind::PropertyAccessExpression {
                return None;
            }
            let access = callee.as_property_access_expression();
            if access.question_dot_token().is_some() {
                return None;
            }
            let object = access.expression();
            let property = access.name();
            if property.kind() != Kind::Identifier {
                return None;
            }
            if object.kind() == Kind::Identifier && object.as_identifier().text() == "Math" {
                return None;
            }
            let method = property.as_identifier().text();
            if !is_string_method(method) {
                return None;
            }
            let object_expr = lower_string_expr(object, types)?;
            let mut args = Vec::new();
            for argument in call.arguments().nodes() {
                args.push(lower_expr(*argument, types).ok()?);
            }
            Some(StringExpr::Method {
                object: Box::new(object_expr),
                method: method.to_owned(),
                args,
            })
        }
        _ => None,
    }
}

fn lower_bool_expr(node: P<Node>, types: &Types<'_>) -> Result<BoolExpr, String> {
    match node.kind() {
        Kind::AwaitExpression => Ok(BoolExpr::Await(Box::new(lower_bool_expr(
            node.as_await_expression().expression(), types,
        )?))),
        Kind::TrueKeyword => Ok(BoolExpr::True),
        Kind::FalseKeyword => Ok(BoolExpr::False),
        Kind::Identifier => Ok(BoolExpr::Var(node.as_identifier().text().to_owned())),
        Kind::ParenthesizedExpression => {
            lower_bool_expr(node.as_parenthesized_expression().expression(), types)
        }
        Kind::PrefixUnaryExpression => {
            let unary = node.as_prefix_unary_expression();
            if unary.operator() == Kind::ExclamationToken {
                Ok(BoolExpr::not(lower_bool_expr(unary.operand(), types)?))
            } else {
                Err(format!("unsupported boolean unary operator {:?}", unary.operator()))
            }
        }
        Kind::BinaryExpression => {
            let binary = node.as_binary_expression();
            let operator = binary.operator_token().kind();
            match operator {
                Kind::AmpersandAmpersandToken => Ok(BoolExpr::and(
                    lower_bool_expr(binary.left(), types)?,
                    lower_bool_expr(binary.right(), types)?,
                )),
                Kind::BarBarToken => Ok(BoolExpr::or(
                    lower_bool_expr(binary.left(), types)?,
                    lower_bool_expr(binary.right(), types)?,
                )),
                Kind::LessThanToken
                | Kind::LessThanEqualsToken
                | Kind::GreaterThanToken
                | Kind::GreaterThanEqualsToken
                | Kind::EqualsEqualsToken
                | Kind::ExclamationEqualsToken
                | Kind::EqualsEqualsEqualsToken
                | Kind::ExclamationEqualsEqualsToken => {
                    let expression = lower_expr(node, types)?;
                    expr_to_bool(expression)
                }
                other => Err(format!("unsupported boolean binary operator {other:?}")),
            }
        }
        Kind::CallExpression => {
            let expression = lower_expr(node, types)?;
            expr_to_bool(expression)
        }
        Kind::AsExpression => lower_bool_expr(node.as_as_expression().expression(), types),
        Kind::SatisfiesExpression => {
            lower_bool_expr(node.as_satisfies_expression().expression(), types)
        }
        Kind::NonNullExpression => lower_bool_expr(node.as_non_null_expression().expression(), types),
        Kind::TypeAssertionExpression => {
            lower_bool_expr(node.as_type_assertion().expression(), types)
        }
        Kind::ConditionalExpression => Err("conditional expressions are only supported at the top level of a let, assignment, return or expression statement".to_owned()),
        other => Err(format!("unsupported boolean expression {other:?}")),
    }
}

fn lower_num_expr(node: P<Node>, types: &Types<'_>) -> Result<NumExpr, String> {
    match node.kind() {
        Kind::AwaitExpression => Ok(NumExpr::Await(Box::new(lower_num_expr(
            node.as_await_expression().expression(), types,
        )?))),
        Kind::NumericLiteral => {
            let text = node.as_numeric_literal().text();
            let value =
                text.parse::<i128>().map_err(|_| format!("invalid numeric literal {text}"))?;
            Ok(NumExpr::Const(value))
        }
        Kind::Identifier => Ok(NumExpr::Var(node.as_identifier().text().to_owned())),
        Kind::ParenthesizedExpression => {
            lower_num_expr(node.as_parenthesized_expression().expression(), types)
        }
        Kind::PrefixUnaryExpression => {
            let unary = node.as_prefix_unary_expression();
            match unary.operator() {
                Kind::MinusToken => Ok(NumExpr::neg(lower_num_expr(unary.operand(), types)?)),
                Kind::PlusToken => lower_num_expr(unary.operand(), types),
                other => Err(format!("unsupported numeric unary operator {other:?}")),
            }
        }
        Kind::BinaryExpression => {
            let binary = node.as_binary_expression();
            let operator = binary.operator_token().kind();
            match operator {
                Kind::PlusToken => Ok(NumExpr::add(
                    lower_num_expr(binary.left(), types)?,
                    lower_num_expr(binary.right(), types)?,
                )),
                Kind::MinusToken => Ok(NumExpr::sub(
                    lower_num_expr(binary.left(), types)?,
                    lower_num_expr(binary.right(), types)?,
                )),
                Kind::AsteriskToken => Ok(NumExpr::mul(
                    lower_num_expr(binary.left(), types)?,
                    lower_num_expr(binary.right(), types)?,
                )),
                Kind::SlashToken => Ok(NumExpr::div(
                    lower_num_expr(binary.left(), types)?,
                    lower_num_expr(binary.right(), types)?,
                )),
                _ => {
                    let expression = lower_expr(node, types)?;
                    expr_to_num(expression)
                }
            }
        }
        Kind::CallExpression
        | Kind::ElementAccessExpression
        | Kind::PropertyAccessExpression => {
            let expression = lower_expr(node, types)?;
            expr_to_num(expression)
        }
        Kind::AsExpression => lower_num_expr(node.as_as_expression().expression(), types),
        Kind::SatisfiesExpression => {
            lower_num_expr(node.as_satisfies_expression().expression(), types)
        }
        Kind::NonNullExpression => lower_num_expr(node.as_non_null_expression().expression(), types),
        Kind::TypeAssertionExpression => {
            lower_num_expr(node.as_type_assertion().expression(), types)
        }
        Kind::ConditionalExpression => Err("conditional expressions are only supported at the top level of a let, assignment, return or expression statement".to_owned()),
        other => Err(format!("unsupported numeric expression {other:?}")),
    }
}

fn expr_to_bool(expression: Expr) -> Result<BoolExpr, String> {
    match expression {
        Expr::Await(inner) => Ok(BoolExpr::Await(Box::new(expr_to_bool(*inner)?))),
        Expr::Bool(boolean) => Ok(boolean),
        Expr::Var(name) => Ok(BoolExpr::Var(name)),
        Expr::Call { name, args } => {
            if let Some((object, method)) = name.rsplit_once('.')
                && object != "Math"
                && is_number_returning_method(method)
            {
                return Err("a number is not a boolean expression".to_owned());
            }
            Ok(BoolExpr::Call { name, args })
        }
        Expr::Num(_) => Err("expected a boolean expression".to_owned()),
        Expr::Array(_) => Err("an array is not a boolean expression".to_owned()),
        Expr::StringArray(_) | Expr::StringSplit { .. } => {
            Err("a string array is not a boolean expression".to_owned())
        }
        Expr::String(_)
        | Expr::StringConcat { .. }
        | Expr::StringValue(_)
        | Expr::StringArrayIndex { .. } => Err("a string is not a boolean expression".to_owned()),
        Expr::Index { .. } => Err("an index expression is not a boolean expression".to_owned()),
        Expr::DynamicError(_) | Expr::Error(_) => {
            Err("new Error is not a boolean expression".to_owned())
        }
    }
}

fn expr_to_num(expression: Expr) -> Result<NumExpr, String> {
    match expression {
        Expr::Await(inner) => Ok(NumExpr::Await(Box::new(expr_to_num(*inner)?))),
        Expr::Num(number) => Ok(number),
        Expr::Var(name) => Ok(NumExpr::Var(name)),
        Expr::Call { name, args } => {
            if let Some((object, method)) = name.rsplit_once('.')
                && object != "Math"
                && is_boolean_returning_method(method)
            {
                return Err("a boolean is not a numeric expression".to_owned());
            }
            Ok(NumExpr::Call { name, args })
        }
        Expr::Bool(_) => Err("expected a numeric expression".to_owned()),
        Expr::Array(_) => Err("an array is not a numeric expression".to_owned()),
        Expr::StringArray(_) | Expr::StringSplit { .. } => {
            Err("a string array is not a numeric expression".to_owned())
        }
        Expr::String(_)
        | Expr::StringConcat { .. }
        | Expr::StringValue(_)
        | Expr::StringArrayIndex { .. } => Err("a string is not a numeric expression".to_owned()),
        Expr::Index { name, index } => Ok(NumExpr::Index { name, index }),
        Expr::DynamicError(_) | Expr::Error(_) => {
            Err("new Error is not a numeric expression".to_owned())
        }
    }
}

fn expr_to_string_expr(expression: &Expr) -> Option<StringExpr> {
    match expression {
        Expr::Await(inner) => Some(StringExpr::Await(Box::new(expr_to_string_expr(inner)?))),
        Expr::Var(name) => Some(StringExpr::Var(name.clone())),
        Expr::String(value) => Some(StringExpr::Const(value.clone())),
        Expr::StringValue(expression) => Some(expression.as_ref().clone()),
        Expr::StringConcat { left, right } => {
            Some(StringExpr::Concat(Box::new(left.clone()), Box::new(right.clone())))
        }
        Expr::Index { name, index } => {
            Some(StringExpr::Index { name: name.clone(), index: *index })
        }
        Expr::StringArrayIndex { array, index } => Some(StringExpr::ArrayIndex {
            array: Box::new(expr_to_string_array_expr(array)?),
            index: *index,
        }),
        Expr::Call { name, args } => {
            let (object, method) = name.rsplit_once('.')?;
            if object == "Math" || !is_string_returning_method(method) {
                return None;
            }
            Some(StringExpr::Method {
                object: Box::new(StringExpr::Var(object.to_owned())),
                method: method.to_owned(),
                args: args.clone(),
            })
        }
        Expr::Num(_)
        | Expr::Bool(_)
        | Expr::Array(_)
        | Expr::StringArray(_)
        | Expr::StringSplit { .. }
        | Expr::DynamicError(_)
        | Expr::Error(_) => None,
    }
}

fn expr_to_string_array_expr(expression: &Expr) -> Option<StringExpr> {
    match expression {
        Expr::Await(inner) => Some(StringExpr::Await(Box::new(expr_to_string_array_expr(inner)?))),
        Expr::StringSplit { object, separator, limit } => {
            let mut args = Vec::new();
            if let Some(separator) = separator {
                args.push(Expr::StringValue(Box::new(separator.clone())));
            }
            if let Some(limit) = limit {
                args.push(Expr::Num(limit.clone()));
            }
            Some(StringExpr::Method { object: object.clone(), method: "split".to_owned(), args })
        }
        Expr::Call { name, args } => {
            let (object, method) = name.rsplit_once('.')?;
            if method != "split" {
                return None;
            }
            Some(StringExpr::Method {
                object: Box::new(StringExpr::Var(object.to_owned())),
                method: "split".to_owned(),
                args: args.clone(),
            })
        }
        _ => None,
    }
}

fn lower_string_array_expr(node: P<Node>, types: &Types<'_>) -> Option<StringExpr> {
    let expression = lower_expr(node, types).ok()?;
    expr_to_string_array_expr(&expression)
}

fn is_definitely_string_expr(expression: &Expr) -> bool {
    match expression {
        Expr::Await(inner) => is_definitely_string_expr(inner),
        Expr::String(_)
        | Expr::StringValue(_)
        | Expr::StringConcat { .. }
        | Expr::StringArrayIndex { .. } => true,
        Expr::Call { name, .. } => {
            let Some((object, method)) = name.rsplit_once('.') else {
                return false;
            };
            object != "Math" && is_string_returning_method(method)
        }
        Expr::Var(_)
        | Expr::Num(_)
        | Expr::Bool(_)
        | Expr::Array(_)
        | Expr::StringArray(_)
        | Expr::StringSplit { .. }
        | Expr::Index { .. }
        | Expr::DynamicError(_)
        | Expr::Error(_) => false,
    }
}

fn expr_type(expression: &Expr, types: &Types<'_>) -> Option<Type> {
    if is_definitely_string_expr(expression) {
        return Some(Type::String);
    }
    match expression {
        Expr::Await(inner) => expr_type(inner, types),
        Expr::Var(name) => types.locals.get(name).copied(),
        Expr::Num(_) => Some(Type::Number),
        Expr::Bool(_) => Some(Type::Boolean),
        Expr::Array(_) => Some(Type::NumberArray),
        Expr::StringArray(_) | Expr::StringSplit { .. } => Some(Type::StringArray),
        Expr::Index { name, .. } => match types.locals.get(&name.value) {
            Some(Type::String | Type::StringArray) => Some(Type::String),
            Some(Type::NumberArray) => Some(Type::Number),
            _ => None,
        },
        Expr::Call { name, .. } => {
            if let Some(signature) = types.functions.get(name) {
                return Some(signature.return_type);
            }
            let (object, method) = name.rsplit_once('.')?;
            if object == "Math" {
                return Some(Type::Number);
            }
            if method == "split" {
                Some(Type::StringArray)
            } else if is_string_returning_method(method) {
                Some(Type::String)
            } else if is_boolean_returning_method(method) {
                Some(Type::Boolean)
            } else if is_number_returning_method(method) {
                Some(Type::Number)
            } else {
                None
            }
        }
        Expr::DynamicError(_) | Expr::Error(_) => Some(Type::Void),
        Expr::String(_)
        | Expr::StringConcat { .. }
        | Expr::StringValue(_)
        | Expr::StringArrayIndex { .. } => Some(Type::String),
    }
}

fn node_type(node: P<Node>, types: &Types<'_>) -> Option<Type> {
    match node.kind() {
        Kind::AwaitExpression => node_type(node.as_await_expression().expression(), types),
        Kind::Identifier => types.locals.get(node.as_identifier().text()).copied(),
        Kind::StringLiteral => Some(Type::String),
        Kind::NumericLiteral => Some(Type::Number),
        Kind::TrueKeyword | Kind::FalseKeyword => Some(Type::Boolean),
        Kind::ParenthesizedExpression => {
            node_type(node.as_parenthesized_expression().expression(), types)
        }
        Kind::PrefixUnaryExpression => {
            let unary = node.as_prefix_unary_expression();
            match unary.operator() {
                Kind::ExclamationToken => Some(Type::Boolean),
                Kind::MinusToken
                | Kind::PlusToken
                | Kind::PlusPlusToken
                | Kind::MinusMinusToken => Some(Type::Number),
                _ => None,
            }
        }
        Kind::BinaryExpression => {
            let binary = node.as_binary_expression();
            match binary.operator_token().kind() {
                Kind::PlusToken => {
                    let left = node_type(binary.left(), types);
                    let right = node_type(binary.right(), types);
                    if left == Some(Type::String) || right == Some(Type::String) {
                        Some(Type::String)
                    } else if left == Some(Type::Number) && right == Some(Type::Number) {
                        Some(Type::Number)
                    } else {
                        None
                    }
                }
                Kind::MinusToken | Kind::AsteriskToken | Kind::SlashToken => Some(Type::Number),
                Kind::LessThanToken
                | Kind::LessThanEqualsToken
                | Kind::GreaterThanToken
                | Kind::GreaterThanEqualsToken
                | Kind::EqualsEqualsToken
                | Kind::EqualsEqualsEqualsToken
                | Kind::ExclamationEqualsToken
                | Kind::ExclamationEqualsEqualsToken
                | Kind::AmpersandAmpersandToken
                | Kind::BarBarToken => Some(Type::Boolean),
                _ => None,
            }
        }
        Kind::CallExpression => {
            let call = node.as_call_expression();
            let callee = call.expression();
            if callee.kind() == Kind::Identifier {
                return types.functions.get(callee.as_identifier().text()).map(|s| s.return_type);
            }
            if callee.kind() == Kind::PropertyAccessExpression {
                let access = callee.as_property_access_expression();
                let object = access.expression();
                let property = access.name();
                if property.kind() == Kind::Identifier {
                    let method = property.as_identifier().text();
                    if object.kind() == Kind::Identifier && object.as_identifier().text() == "Math"
                    {
                        return Some(Type::Number);
                    }
                    if node_type(object, types) == Some(Type::String) {
                        if method == "split" {
                            return Some(Type::StringArray);
                        }
                        if is_string_returning_method(method) {
                            return Some(Type::String);
                        }
                        if is_boolean_returning_method(method) {
                            return Some(Type::Boolean);
                        }
                        if is_number_returning_method(method) {
                            return Some(Type::Number);
                        }
                    }
                }
            }
            None
        }
        Kind::ElementAccessExpression => {
            let access = node.as_element_access_expression();
            let target = skip_awaits(access.expression()).0;
            if target.kind() == Kind::Identifier {
                match types.locals.get(target.as_identifier().text()) {
                    Some(Type::String | Type::StringArray) => Some(Type::String),
                    Some(Type::NumberArray) => Some(Type::Number),
                    _ => None,
                }
            } else if node_type(target, types) == Some(Type::StringArray) {
                Some(Type::String)
            } else {
                None
            }
        }
        Kind::PropertyAccessExpression => {
            let access = node.as_property_access_expression();
            let object = access.expression();
            let property = access.name();
            if property.kind() == Kind::Identifier {
                let property_name = property.as_identifier().text();
                if property_name == "length" {
                    return Some(Type::Number);
                }
                if object.kind() == Kind::Identifier
                    && object.as_identifier().text() == "Math"
                    && matches!(
                        property_name,
                        "PI" | "E" | "SQRT2" | "SQRT1_2" | "LN2" | "LN10" | "LOG2E" | "LOG10E"
                    )
                {
                    return Some(Type::Number);
                }
            }
            None
        }
        Kind::ArrayLiteralExpression => {
            let literal = node.as_array_literal_expression();
            let elements = literal.elements().nodes();
            if is_string_array_literal(elements, types) {
                Some(Type::StringArray)
            } else {
                Some(Type::NumberArray)
            }
        }
        Kind::NewExpression => Some(Type::Void),
        Kind::AsExpression => node_type(node.as_as_expression().expression(), types),
        Kind::SatisfiesExpression => node_type(node.as_satisfies_expression().expression(), types),
        Kind::NonNullExpression => node_type(node.as_non_null_expression().expression(), types),
        Kind::TypeAssertionExpression => node_type(node.as_type_assertion().expression(), types),
        _ => None,
    }
}

fn collect_variable_types(node: P<Node>, types: &mut Types<'_>) {
    match node.kind() {
        Kind::Block => {
            for statement in node.as_block().statements().nodes() {
                collect_variable_types(*statement, types);
            }
        }
        Kind::VariableStatement => {
            let statement = node.as_variable_statement();
            collect_variable_declaration_list_types(statement.declaration_list(), types);
        }
        Kind::IfStatement => {
            let statement = node.as_if_statement();
            collect_variable_types(statement.then_statement(), types);
            if let Some(else_statement) = statement.else_statement() {
                collect_variable_types(else_statement, types);
            }
        }
        Kind::WhileStatement => {
            collect_variable_types(node.as_while_statement().statement(), types);
        }
        Kind::ForStatement => {
            let statement = node.as_for_statement();
            if let Some(initializer) = statement.initializer()
                && initializer.kind() == Kind::VariableDeclarationList
            {
                collect_variable_declaration_list_types(initializer, types);
            }
            collect_variable_types(statement.statement(), types);
        }
        Kind::ForOfStatement => {
            let statement = node.as_for_in_or_of_statement();
            let iterable = skip_awaits(statement.expression()).0;
            let inferred = if iterable.kind() == Kind::ArrayLiteralExpression {
                let literal = iterable.as_array_literal_expression();
                let elements = literal.elements().nodes();
                if is_string_array_literal(elements, types) {
                    Some(Type::String)
                } else {
                    Some(Type::Number)
                }
            } else if iterable.kind() == Kind::StringLiteral {
                Some(Type::String)
            } else if iterable.kind() == Kind::Identifier {
                match types.locals.get(iterable.as_identifier().text()) {
                    Some(Type::NumberArray) => Some(Type::Number),
                    Some(Type::StringArray | Type::String) => Some(Type::String),
                    _ => None,
                }
            } else {
                None
            };
            let initializer = statement.initializer();
            if initializer.kind() == Kind::VariableDeclarationList {
                let list = initializer.as_variable_declaration_list();
                for declaration in list.declarations().nodes() {
                    let declaration = declaration.as_variable_declaration();
                    let name = declaration.name();
                    if name.kind() == Kind::Identifier {
                        let ty = match declaration.type_() {
                            Some(type_node) => lower_type(type_node).ok(),
                            None => inferred,
                        };
                        if let Some(ty) = ty {
                            types.locals.insert(name.as_identifier().text().to_owned(), ty);
                        }
                    }
                }
            }
            collect_variable_types(statement.statement(), types);
        }
        Kind::DoStatement => {
            collect_variable_types(node.as_do_statement().statement(), types);
        }
        Kind::SwitchStatement => {
            let statement = node.as_switch_statement();
            let case_block = statement.case_block().as_case_block();
            for clause in case_block.clauses().nodes() {
                match clause.kind() {
                    Kind::CaseClause => {
                        for statement in clause.as_case_clause().statements().nodes() {
                            collect_variable_types(*statement, types);
                        }
                    }
                    Kind::DefaultClause => {
                        for statement in clause.as_default_clause().statements().nodes() {
                            collect_variable_types(*statement, types);
                        }
                    }
                    _ => {}
                }
            }
        }
        Kind::TryStatement => {
            let statement = node.as_try_statement();
            collect_variable_types(statement.try_block(), types);
            if let Some(catch_clause) = statement.catch_clause() {
                let catch_clause = catch_clause.as_catch_clause();
                if let Some(declaration) = catch_clause.variable_declaration() {
                    let declaration = declaration.as_variable_declaration();
                    let name = declaration.name();
                    if name.kind() == Kind::Identifier {
                        let ty = match declaration.type_() {
                            Some(type_node) => lower_type(type_node).ok(),
                            None => None,
                        };
                        if let Some(ty) = ty {
                            types.locals.insert(name.as_identifier().text().to_owned(), ty);
                        }
                    }
                }
                collect_variable_types(catch_clause.block(), types);
            }
            if let Some(block) = statement.finally_block() {
                collect_variable_types(block, types);
            }
        }
        _ => {}
    }
}

fn collect_variable_declaration_list_types(node: P<Node>, types: &mut Types<'_>) {
    let list = node.as_variable_declaration_list();
    for declaration in list.declarations().nodes() {
        let declaration = declaration.as_variable_declaration();
        let name = declaration.name();
        if name.kind() != Kind::Identifier {
            continue;
        }
        let ty = match declaration.type_() {
            Some(type_node) => lower_type(type_node).ok(),
            None => declaration
                .initializer()
                .and_then(|initializer| infer_expr_type(initializer, types)),
        };
        if let Some(ty) = ty {
            types.locals.insert(name.as_identifier().text().to_owned(), ty);
        }
    }
}

fn line_of(source: &str, offset: u32) -> u32 {
    let end = (offset as usize).min(source.len());
    let count = source.as_bytes().iter().take(end).filter(|byte| **byte == b'\n').count();
    u32::try_from(count + 1).unwrap_or(u32::MAX)
}

fn first_code_offset(source: &str, node: P<Node>) -> u32 {
    let start = node.pos().source_offset().unwrap_or(0) as usize;
    let end = node.end().source_offset().unwrap_or(0) as usize;
    let bytes = source.as_bytes();
    let mut index = start.min(bytes.len());
    let end = end.min(bytes.len());
    if index == 0 && bytes.starts_with(&[0xEF, 0xBB, 0xBF]) {
        index = 3;
    }
    while index < end {
        let byte = bytes[index];
        if byte.is_ascii_whitespace() {
            index += 1;
            continue;
        }
        if byte == b'/' && index + 1 < end {
            if bytes[index + 1] == b'/' {
                index += 2;
                while index < end && bytes[index] != b'\n' {
                    index += 1;
                }
                continue;
            }
            if bytes[index + 1] == b'*' {
                index += 2;
                while index + 1 < end && !(bytes[index] == b'*' && bytes[index + 1] == b'/') {
                    index += 1;
                }
                index = (index + 2).min(end);
                continue;
            }
        }
        break;
    }
    index as u32
}
