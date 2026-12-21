//! Contract annotations and the small formula language used by them.
//!
//! Annotations are ordinary comments:
//!
//! ```text
//! // @requires x >= 0
//! // @ensures result >= 0
//! ```
//!
//! JSDoc-style blocks (`/** ... */`) are accepted as well.

use crate::ir::{BoolExpr, CmpOp, Expr, NumExpr};

/// The kind of a contract annotation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AnnotationKind {
    Requires,
    Ensures,
    Invariant,
    Decreases,
    Trusted,
    Verified,
    Total,
    NeverPanics,
    Assert,
    Assume,
}

/// One annotation found in a source file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Annotation {
    pub kind: AnnotationKind,
    pub text: String,
    pub line: u32,
}

/// Parse all annotations from a source file.
pub fn parse_annotations(source: &str) -> Vec<Annotation> {
    let mut annotations = Vec::new();
    for (index, line) in source.lines().enumerate() {
        let line_number = (index + 1) as u32;
        let line = line.strip_prefix('\u{FEFF}').unwrap_or(line);
        let trimmed = line.trim();
        let rest = if let Some(rest) = trimmed.strip_prefix("//") {
            rest.trim()
        } else if let Some(rest) = trimmed.strip_prefix("/*") {
            rest.trim().strip_suffix("*/").unwrap_or(rest.trim()).trim()
        } else if let Some(rest) = trimmed.strip_prefix('*') {
            rest.trim().strip_suffix("*/").unwrap_or(rest.trim()).trim()
        } else {
            continue;
        };
        let Some(rest) = rest.strip_prefix('@') else {
            continue;
        };
        let mut parts = rest.splitn(2, char::is_whitespace);
        let tag = parts.next().unwrap_or("");
        let text = parts.next().unwrap_or("").trim();
        let kind = match tag {
            "requires" => AnnotationKind::Requires,
            "ensures" => AnnotationKind::Ensures,
            "invariant" => AnnotationKind::Invariant,
            "decreases" => AnnotationKind::Decreases,
            "trusted" => AnnotationKind::Trusted,
            "verified" => AnnotationKind::Verified,
            "total" => AnnotationKind::Total,
            "never_panics" => AnnotationKind::NeverPanics,
            "assert" => AnnotationKind::Assert,
            "assume" => AnnotationKind::Assume,
            _ => continue,
        };
        annotations.push(Annotation { kind, text: text.to_owned(), line: line_number });
    }
    annotations
}

/// Return the annotations in the contiguous comment block immediately before
/// `line` (1-based).
pub fn annotations_before(source: &str, annotations: &[Annotation], line: u32) -> Vec<Annotation> {
    let lines: Vec<&str> = source.lines().collect();
    let mut block_start = line;
    while block_start > 1 {
        let previous = block_start - 1;
        let Some(text) = lines.get((previous - 1) as usize) else {
            break;
        };
        let text = text.strip_prefix('\u{FEFF}').unwrap_or(text);
        if is_comment_or_blank(text) {
            block_start = previous;
        } else {
            break;
        }
    }
    annotations
        .iter()
        .filter(|annotation| annotation.line >= block_start && annotation.line < line)
        .cloned()
        .collect()
}

fn is_comment_or_blank(line: &str) -> bool {
    let trimmed = line.trim();
    trimmed.is_empty()
        || trimmed.starts_with("//")
        || trimmed.starts_with("/*")
        || trimmed.starts_with('*')
        || trimmed.ends_with("*/")
}

/// Parse a formula annotation.
pub fn parse_formula(text: &str) -> Result<BoolExpr, String> {
    let tokens = tokenize(text)?;
    let mut parser = Parser::new(tokens);
    let expression = parser.parse_iff()?;
    let formula = as_bool(expression)?;
    if !parser.at_end() {
        return Err(format!("unexpected token {:?}", parser.peek()));
    }
    Ok(formula)
}

/// Parse a numeric annotation (for `@decreases`).
pub fn parse_num(text: &str) -> Result<NumExpr, String> {
    let tokens = tokenize(text)?;
    let mut parser = Parser::new(tokens);
    let expression = parser.parse_additive()?;
    let number = as_num(expression)?;
    if !parser.at_end() {
        return Err(format!("unexpected token {:?}", parser.peek()));
    }
    Ok(number)
}

fn as_bool(expression: Expr) -> Result<BoolExpr, String> {
    match expression {
        Expr::Await(_) => Err("await is not allowed in contracts".to_owned()),
        Expr::Bool(value) => Ok(value),
        Expr::Num(NumExpr::Var(name)) | Expr::Var(name) => Ok(BoolExpr::Var(name)),
        Expr::Num(_) => Err("expected a boolean expression".to_owned()),
        Expr::Call { .. } => Err("calls are not allowed in contracts".to_owned()),
        Expr::Array(_) | Expr::StringArray(_) | Expr::StringSplit { .. } => {
            Err("arrays are not allowed in contracts".to_owned())
        }
        Expr::String(_)
        | Expr::StringConcat { .. }
        | Expr::StringValue(_)
        | Expr::StringArrayIndex { .. } => Err("strings are not allowed in contracts".to_owned()),
        Expr::Index { .. } => Err("indexing is not allowed in contracts".to_owned()),
        Expr::Error(_) | Expr::DynamicError(_) => {
            Err("new Error is not allowed in contracts".to_owned())
        }
    }
}

fn as_num(expression: Expr) -> Result<NumExpr, String> {
    match expression {
        Expr::Await(_) => Err("await is not allowed in contracts".to_owned()),
        Expr::Num(value) => Ok(value),
        Expr::Var(name) => Ok(NumExpr::Var(name)),
        Expr::Bool(_) => Err("expected a numeric expression".to_owned()),
        Expr::Call { .. } => Err("calls are not allowed in contracts".to_owned()),
        Expr::Array(_) | Expr::StringArray(_) | Expr::StringSplit { .. } => {
            Err("arrays are not allowed in contracts".to_owned())
        }
        Expr::String(_)
        | Expr::StringConcat { .. }
        | Expr::StringValue(_)
        | Expr::StringArrayIndex { .. } => Err("strings are not allowed in contracts".to_owned()),
        Expr::Index { .. } => Err("indexing is not allowed in contracts".to_owned()),
        Expr::Error(_) | Expr::DynamicError(_) => {
            Err("new Error is not allowed in contracts".to_owned())
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Token {
    Ident(String),
    Number(i128),
    Op(&'static str),
    Eof,
}

fn tokenize(input: &str) -> Result<Vec<Token>, String> {
    let chars: Vec<char> = input.chars().collect();
    let mut tokens = Vec::new();
    let mut index = 0;
    while index < chars.len() {
        let ch = chars[index];
        if ch.is_whitespace() {
            index += 1;
            continue;
        }
        if ch.is_ascii_digit() {
            let start = index;
            while index < chars.len() && chars[index].is_ascii_digit() {
                index += 1;
            }
            let text: String = chars[start..index].iter().collect();
            let value = text.parse::<i128>().map_err(|_| format!("invalid number {text}"))?;
            tokens.push(Token::Number(value));
            continue;
        }
        if ch.is_ascii_alphabetic() || ch == '_' {
            let start = index;
            while index < chars.len()
                && (chars[index].is_ascii_alphanumeric() || chars[index] == '_')
            {
                index += 1;
            }
            let text: String = chars[start..index].iter().collect();
            tokens.push(Token::Ident(text));
            continue;
        }
        let multi = ["<=>", "=>", "<=", ">=", "==", "!=", "&&", "||"];
        let mut matched = None;
        for op in multi {
            if starts_with(&chars, index, op) {
                matched = Some(op);
                break;
            }
        }
        if let Some(op) = matched {
            tokens.push(Token::Op(op));
            index += op.chars().count();
            continue;
        }
        let single = match ch {
            '+' => Some("+"),
            '-' => Some("-"),
            '*' => Some("*"),
            '/' => Some("/"),
            '(' => Some("("),
            ')' => Some(")"),
            '!' => Some("!"),
            '<' => Some("<"),
            '>' => Some(">"),
            _ => None,
        };
        let Some(op) = single else {
            return Err(format!("unexpected character {ch:?} in contract"));
        };
        tokens.push(Token::Op(op));
        index += 1;
    }
    tokens.push(Token::Eof);
    Ok(tokens)
}

fn starts_with(chars: &[char], index: usize, pattern: &str) -> bool {
    pattern.chars().enumerate().all(|(offset, ch)| chars.get(index + offset) == Some(&ch))
}

struct Parser {
    tokens: Vec<Token>,
    position: usize,
}

impl Parser {
    fn new(tokens: Vec<Token>) -> Parser {
        Parser { tokens, position: 0 }
    }

    fn peek(&self) -> Token {
        self.tokens.get(self.position).cloned().unwrap_or(Token::Eof)
    }

    fn next(&mut self) -> Token {
        let token = self.peek();
        if self.position < self.tokens.len() {
            self.position += 1;
        }
        token
    }

    fn at_end(&self) -> bool {
        matches!(self.peek(), Token::Eof)
    }

    fn eat_op(&mut self, op: &str) -> bool {
        if let Token::Op(found) = self.peek()
            && found == op
        {
            self.position += 1;
            return true;
        }
        false
    }

    fn expect_op(&mut self, op: &str) -> Result<(), String> {
        if self.eat_op(op) { Ok(()) } else { Err(format!("expected {op}, got {:?}", self.peek())) }
    }

    fn expect_ident(&mut self) -> Result<String, String> {
        match self.next() {
            Token::Ident(name) => Ok(name),
            other => Err(format!("expected an identifier, got {other:?}")),
        }
    }

    fn parse_iff(&mut self) -> Result<Expr, String> {
        let mut left = self.parse_implies()?;
        while self.eat_op("<=>") {
            let right = self.parse_implies()?;
            left = Expr::Bool(BoolExpr::iff(as_bool(left)?, as_bool(right)?));
        }
        Ok(left)
    }

    fn parse_implies(&mut self) -> Result<Expr, String> {
        let left = self.parse_or()?;
        if self.eat_op("=>") {
            let right = self.parse_implies()?;
            return Ok(Expr::Bool(BoolExpr::implies(as_bool(left)?, as_bool(right)?)));
        }
        Ok(left)
    }

    fn parse_or(&mut self) -> Result<Expr, String> {
        let mut left = self.parse_and()?;
        while self.eat_op("||") {
            let right = self.parse_and()?;
            left = Expr::Bool(BoolExpr::or(as_bool(left)?, as_bool(right)?));
        }
        Ok(left)
    }

    fn parse_and(&mut self) -> Result<Expr, String> {
        let mut left = self.parse_not()?;
        while self.eat_op("&&") {
            let right = self.parse_not()?;
            left = Expr::Bool(BoolExpr::and(as_bool(left)?, as_bool(right)?));
        }
        Ok(left)
    }

    fn parse_not(&mut self) -> Result<Expr, String> {
        if self.eat_op("!") {
            let value = self.parse_not()?;
            return Ok(Expr::Bool(BoolExpr::not(as_bool(value)?)));
        }
        self.parse_comparison()
    }

    fn parse_comparison(&mut self) -> Result<Expr, String> {
        let left = self.parse_additive()?;
        let op = match self.peek() {
            Token::Op(op) if matches!(op, "<" | "<=" | ">" | ">=" | "==" | "!=") => Some(op),
            _ => None,
        };
        let Some(op) = op else {
            return Ok(left);
        };
        self.next();
        let right = self.parse_additive()?;
        if op == "==" || op == "!=" {
            if let (Ok(left_num), Ok(right_num)) = (as_num(left.clone()), as_num(right.clone())) {
                let comparison = BoolExpr::compare(
                    if op == "==" { CmpOp::Eq } else { CmpOp::Ne },
                    left_num,
                    right_num,
                );
                return Ok(Expr::Bool(comparison));
            }
            let left_bool = as_bool(left)?;
            let right_bool = as_bool(right)?;
            let equality = BoolExpr::iff(left_bool, right_bool);
            return Ok(Expr::Bool(if op == "==" { equality } else { BoolExpr::not(equality) }));
        }
        let left = as_num(left)?;
        let right = as_num(right)?;
        let comparison = match op {
            "<" => CmpOp::Lt,
            "<=" => CmpOp::Le,
            ">" => CmpOp::Gt,
            ">=" => CmpOp::Ge,
            _ => return Err(format!("unsupported comparison {op}")),
        };
        Ok(Expr::Bool(BoolExpr::compare(comparison, left, right)))
    }

    fn parse_additive(&mut self) -> Result<Expr, String> {
        let mut left = self.parse_multiplicative()?;
        loop {
            if self.eat_op("+") {
                let right = self.parse_multiplicative()?;
                left = Expr::Num(NumExpr::add(as_num(left)?, as_num(right)?));
            } else if self.eat_op("-") {
                let right = self.parse_multiplicative()?;
                left = Expr::Num(NumExpr::sub(as_num(left)?, as_num(right)?));
            } else {
                break;
            }
        }
        Ok(left)
    }

    fn parse_multiplicative(&mut self) -> Result<Expr, String> {
        let mut left = self.parse_unary()?;
        loop {
            if self.eat_op("*") {
                let right = self.parse_unary()?;
                left = Expr::Num(NumExpr::mul(as_num(left)?, as_num(right)?));
            } else if self.eat_op("/") {
                let right = self.parse_unary()?;
                left = Expr::Num(NumExpr::div(as_num(left)?, as_num(right)?));
            } else {
                break;
            }
        }
        Ok(left)
    }

    fn parse_unary(&mut self) -> Result<Expr, String> {
        if self.eat_op("-") {
            let value = self.parse_unary()?;
            return Ok(Expr::Num(NumExpr::neg(as_num(value)?)));
        }
        self.parse_primary()
    }

    fn parse_primary(&mut self) -> Result<Expr, String> {
        match self.next() {
            Token::Number(value) => Ok(Expr::Num(NumExpr::Const(value))),
            Token::Ident(name) if name == "true" => Ok(Expr::Bool(BoolExpr::True)),
            Token::Ident(name) if name == "false" => Ok(Expr::Bool(BoolExpr::False)),
            Token::Ident(name) if name == "old" && self.eat_op("(") => {
                let argument = self.expect_ident()?;
                self.expect_op(")")?;
                Ok(Expr::Num(NumExpr::Var(format!("old({argument})"))))
            }
            Token::Ident(name) => Ok(Expr::Num(NumExpr::Var(name))),
            Token::Op("(") => {
                let value = self.parse_iff()?;
                self.expect_op(")")?;
                Ok(value)
            }
            other => Err(format!("unexpected token {other:?}")),
        }
    }
}
