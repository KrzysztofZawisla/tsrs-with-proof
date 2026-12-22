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

use tsrs_ast::{Kind, Node, SourceFile};
use tsrs_core::P;

use crate::ir::{BoolExpr, CmpOp, Expr, NumExpr, SourceSpan, StringExpr};

/// The kind of a contract annotation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AnnotationKind {
    Pure,
    Reads,
    Modifies,
    Preserves,
    Collections,
    Schedule,
    Finite,
    Predicate,
    Ghost,
    Requires,
    Ensures,
    Invariant,
    Decreases,
    Trusted,
    Verified,
    Total,
    NeverPanics,
    NoThrow,
    Signals,
    Nonlinear,
    Ieee754,
    Heap,
    Assert,
    Assume,
}

/// One annotation found in a source file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Annotation {
    pub kind: AnnotationKind,
    pub text: String,
    pub line: u32,
    pub span: SourceSpan,
    pub text_start: u32,
}

/// Annotations in the leading comment trivia of `node`.
pub(crate) fn annotations_for_node(file: P<SourceFile>, node: P<Node>) -> Vec<Annotation> {
    let text = file.text();
    let position = node.pos().source_offset().unwrap_or(0);
    let first_code = tsrs_scanner::get_token_pos_of_node(node, file, false).max(position);
    let line_starts = tsrs_scanner::get_ecma_line_starts(&*file);
    let mut annotations = Vec::new();
    for (kind, start, end) in leading_comment_ranges(text, position, first_code) {
        let (line, _) = tsrs_core::position_to_line_and_byte_offset(start, line_starts);
        let line_start = line_starts.get(line).copied().unwrap_or(0) as usize;
        let prefix = &text[line_start..start as usize];
        if !prefix_is_trivia(prefix) {
            continue;
        }
        let comment = &text[start as usize..end as usize];
        match kind {
            Kind::SingleLineCommentTrivia => {
                if let Some(rest) = comment.strip_prefix("//") {
                    let trimmed = rest.trim();
                    if let Some(mut annotation) = parse_annotation(trimmed) {
                        let content_start = start as usize
                            + 2
                            + (trimmed.as_ptr() as usize - rest.as_ptr() as usize);
                        annotation.span = span_at(
                            file,
                            content_start as u32,
                            (content_start + trimmed.len()) as u32,
                        );
                        annotation.text_start =
                            (content_start + annotation_text_offset(trimmed)) as u32;
                        annotation.line = annotation.span.line;
                        annotations.push(annotation);
                    }
                }
            }
            Kind::MultiLineCommentTrivia => {
                let inner = comment.strip_prefix("/*").unwrap_or(comment);
                let inner = inner.strip_suffix("*/").unwrap_or(inner);
                let inner_start = (start as usize + 2) as u32;
                for raw_line in source_lines(inner) {
                    let raw_offset = raw_line.as_ptr() as usize - inner.as_ptr() as usize;
                    let trimmed = raw_line.trim();
                    let trimmed_offset =
                        raw_offset + (trimmed.as_ptr() as usize - raw_line.as_ptr() as usize);
                    let content = trimmed.strip_prefix('*').map_or(trimmed, str::trim_start);
                    let content_offset =
                        trimmed_offset + (content.as_ptr() as usize - trimmed.as_ptr() as usize);
                    if let Some(mut annotation) = parse_annotation(content) {
                        annotation.span = span_at(
                            file,
                            inner_start + content_offset as u32,
                            inner_start + content_offset as u32 + content.len() as u32,
                        );
                        annotation.text_start = inner_start
                            + content_offset as u32
                            + annotation_text_offset(content) as u32;
                        annotation.line = annotation.span.line;
                        annotations.push(annotation);
                    }
                }
            }
            _ => {}
        }
    }
    // A boundary invariant is both an entry premise and an exit obligation.
    // Expand here so callers, summaries and the implementation agree.
    if node.kind() == Kind::FunctionDeclaration
        && annotations.iter().any(|a| a.kind == AnnotationKind::Collections)
    {
        let exceptional = annotations.iter().any(|a| a.kind == AnnotationKind::Signals);
        let mut posts = Vec::new();
        for a in &mut annotations {
            if a.kind == AnnotationKind::Invariant {
                a.kind = AnnotationKind::Requires;
                posts.push(Annotation { kind: AnnotationKind::Ensures, ..a.clone() });
                if exceptional {
                    posts.push(Annotation { kind: AnnotationKind::Signals, ..a.clone() });
                }
            }
        }
        annotations.extend(posts);
    }
    annotations
}

/// Comment ranges in the leading trivia between `start` and the first code token.
///
/// The scanner's own leading-comment iterator does not start collecting after
/// U+2028/U+2029, so this small scanner operates only on the trivia range.
fn leading_comment_ranges(text: &str, start: u32, end: u32) -> Vec<(Kind, u32, u32)> {
    let bytes = text.as_bytes();
    let mut index = (start as usize).min(bytes.len());
    let end = (end as usize).min(bytes.len());
    let mut ranges = Vec::new();
    while index < end {
        let character = text[index..].chars().next().unwrap_or('\0');
        if character.is_whitespace() || character == '\u{FEFF}' {
            index += character.len_utf8();
            continue;
        }
        if text[index..].starts_with("//") {
            let range_start = index;
            index += 2;
            while index < end {
                let character = text[index..].chars().next().unwrap_or('\0');
                if matches!(character, '\n' | '\r' | '\u{2028}' | '\u{2029}') {
                    break;
                }
                index += character.len_utf8();
            }
            ranges.push((Kind::SingleLineCommentTrivia, range_start as u32, index as u32));
            continue;
        }
        if text[index..].starts_with("/*") {
            let range_start = index;
            index += 2;
            if let Some(offset) = text[index..end].find("*/") {
                index += offset + 2;
            } else {
                index = end;
            }
            ranges.push((Kind::MultiLineCommentTrivia, range_start as u32, index as u32));
            continue;
        }
        break;
    }
    ranges
}

fn prefix_is_trivia(prefix: &str) -> bool {
    let mut index = 0;
    while index < prefix.len() {
        let character = prefix[index..].chars().next().unwrap_or('\0');
        if character.is_whitespace() || character == '\u{FEFF}' {
            index += character.len_utf8();
            continue;
        }
        if prefix[index..].starts_with("/*") {
            let Some(offset) = prefix[index + 2..].find("*/") else {
                return false;
            };
            index += 2 + offset + 2;
            continue;
        }
        return false;
    }
    true
}

fn span_at(file: P<SourceFile>, start: u32, end: u32) -> SourceSpan {
    let (line, character) =
        tsrs_scanner::get_ecma_line_and_utf16_character_of_position(&*file, start);
    SourceSpan { start, end, line: line as u32 + 1, column: character + 1 }
}

fn parse_annotation(rest: &str) -> Option<Annotation> {
    let rest = rest.trim().strip_prefix('@')?;
    let mut parts = rest.splitn(2, char::is_whitespace);
    let tag = parts.next().unwrap_or("");
    let text = parts.next().unwrap_or("").trim();
    let kind = match tag {
        "pure" => AnnotationKind::Pure,
        "reads" => AnnotationKind::Reads,
        "modifies" => AnnotationKind::Modifies,
        "preserves" => AnnotationKind::Preserves,
        "collections" => AnnotationKind::Collections,
        "schedule" => AnnotationKind::Schedule,
        "finite" => AnnotationKind::Finite,
        "predicate" => AnnotationKind::Predicate,
        "ghost" => AnnotationKind::Ghost,
        "requires" => AnnotationKind::Requires,
        "ensures" => AnnotationKind::Ensures,
        "invariant" => AnnotationKind::Invariant,
        "decreases" => AnnotationKind::Decreases,
        "trusted" => AnnotationKind::Trusted,
        "verified" => AnnotationKind::Verified,
        "total" => AnnotationKind::Total,
        "never_panics" => AnnotationKind::NeverPanics,
        "nonlinear" => AnnotationKind::Nonlinear,
        "heap" => AnnotationKind::Heap,
        "ieee754" => AnnotationKind::Ieee754,
        "signals" => AnnotationKind::Signals,
        "no_throw" => AnnotationKind::NoThrow,
        "assert" => AnnotationKind::Assert,
        "assume" => AnnotationKind::Assume,
        _ => return None,
    };
    Some(Annotation {
        kind,
        text: text.to_owned(),
        line: 0,
        span: SourceSpan::default(),
        text_start: 0,
    })
}

fn annotation_text_offset(content: &str) -> usize {
    let rest = content.strip_prefix('@').unwrap_or(content);
    let tag_end = rest.find(char::is_whitespace).unwrap_or(rest.len());
    let after_tag = &rest[tag_end..];
    let trimmed = after_tag.trim_start();
    1 + tag_end + (after_tag.len() - trimmed.len())
}

/// Split source text using ECMAScript line terminators.
fn source_lines(source: &str) -> Vec<&str> {
    let bytes = source.as_bytes();
    let mut lines = Vec::new();
    let mut start = 0;
    let mut index = 0;
    while index < bytes.len() {
        if bytes[index] == b'\r' {
            lines.push(&source[start..index]);
            index += if index + 1 < bytes.len() && bytes[index + 1] == b'\n' { 2 } else { 1 };
            start = index;
        } else if bytes[index] == b'\n' {
            lines.push(&source[start..index]);
            index += 1;
            start = index;
        } else if bytes[index] == 0xE2
            && index + 2 < bytes.len()
            && bytes[index + 1] == 0x80
            && matches!(bytes[index + 2], 0xA8 | 0xA9)
        {
            lines.push(&source[start..index]);
            index += 3;
            start = index;
        } else {
            index += 1;
        }
    }
    if start < bytes.len() {
        lines.push(&source[start..]);
    }
    lines
}

/// One-based line number containing `offset`, counting all ECMAScript line terminators.
pub fn line_number_at(source: &str, offset: u32) -> u32 {
    let bytes = source.as_bytes();
    let end = (offset as usize).min(bytes.len());
    let mut line: u32 = 1;
    let mut index = 0;
    while index < end {
        if bytes[index] == b'\r' {
            line = line.saturating_add(1);
            index += 1;
            if index < end && bytes[index] == b'\n' {
                index += 1;
            }
        } else if bytes[index] == b'\n' {
            line = line.saturating_add(1);
            index += 1;
        } else if bytes[index] == 0xE2
            && index + 2 < end
            && bytes[index + 1] == 0x80
            && matches!(bytes[index + 2], 0xA8 | 0xA9)
        {
            line = line.saturating_add(1);
            index += 3;
        } else {
            index += 1;
        }
    }
    line
}

/// Parse a formula annotation.
pub fn parse_formula(text: &str) -> Result<BoolExpr, String> {
    parse_condition(text, false, &Predicates::default())
}

pub fn parse_heap_formula(text: &str) -> Result<BoolExpr, String> {
    parse_condition(text, true, &Predicates::default())
}

pub fn parse_condition(
    text: &str,
    heap: bool,
    predicates: &Predicates,
) -> Result<BoolExpr, String> {
    let tokens = tokenize(text)?;
    let tokens = predicates.expand(&tokens, 0, &mut 8192)?;
    let mut parser = Parser::new(tokens);
    parser.heap = heap;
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
        Expr::Array(_) | Expr::BoolArray(_) | Expr::StringArray(_) | Expr::StringSplit { .. } => {
            Err("arrays are not allowed in contracts".to_owned())
        }
        Expr::Record(_) | Expr::Field { .. } => {
            Err("objects are not allowed in contracts".to_owned())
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
        Expr::Array(_) | Expr::BoolArray(_) | Expr::StringArray(_) | Expr::StringSplit { .. } => {
            Err("arrays are not allowed in contracts".to_owned())
        }
        Expr::Record(_) | Expr::Field { .. } => {
            Err("objects are not allowed in contracts".to_owned())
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
    Text(String),
    Number(i128),
    Decimal(String),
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
        if ch == '"' || ch == char::from(39) {
            index += 1;
            let mut value = String::new();
            while let Some(&next) = chars.get(index) {
                if next == ch {
                    break;
                }
                if next == char::from(92) {
                    return Err("escaped string literals in contracts are unsupported".to_owned());
                }
                value.push(next);
                index += 1;
            }
            if index == chars.len() {
                return Err("unterminated contract string".to_owned());
            }
            index += 1;
            tokens.push(Token::Text(value));
            continue;
        }
        if ch.is_ascii_digit() {
            let start = index;
            while index < chars.len() && chars[index].is_ascii_digit() {
                index += 1;
            }
            if chars.get(index) == Some(&'.')
                && chars.get(index + 1).is_some_and(char::is_ascii_digit)
            {
                index += 1;
                while index < chars.len() && chars[index].is_ascii_digit() {
                    index += 1;
                }
                tokens.push(Token::Decimal(chars[start..index].iter().collect()));
                continue;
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
            ',' => Some(","),
            '[' => Some("["),
            ']' => Some("]"),
            '.' => Some("."),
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
    heap: bool,
    tokens: Vec<Token>,
    position: usize,
}

impl Parser {
    fn new(tokens: Vec<Token>) -> Parser {
        Parser { tokens, position: 0, heap: false }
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
            if matches!(left, Expr::String(_)) || matches!(right, Expr::String(_)) {
                let text = |value| match value {
                    Expr::String(s) => Ok(StringExpr::Const(s)),
                    Expr::Num(NumExpr::Var(name)) => Ok(StringExpr::Var(name)),
                    _ => Err("expected a string variable or literal".to_owned()),
                };
                let eq = BoolExpr::StringEq { left: text(left)?, right: text(right)? };
                return Ok(Expr::Bool(if op == "==" { eq } else { BoolExpr::not(eq) }));
            }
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
        let value = self.parse_primary()?;
        if self.eat_op("[") {
            let Expr::Num(NumExpr::Var(name)) = value else {
                return Err("expected local array name".to_owned());
            };
            let index = as_num(self.parse_additive()?)?;
            self.expect_op("]")?;
            return Ok(Expr::Num(NumExpr::DynamicIndex {
                name: crate::ir::StaticOperand { value: name, awaits: 0 },
                index: Box::new(index),
                span: SourceSpan::default(),
            }));
        }
        if !self.eat_op(".") {
            return Ok(value);
        }
        let field = self.expect_ident()?;
        if self.heap
            && let Expr::Num(NumExpr::Var(name)) = &value
        {
            return Ok(Expr::Num(NumExpr::Var(format!("{name}.{field}"))));
        }
        if field != "length" {
            return Err("only string length is supported in contracts".to_owned());
        }
        let text = match value {
            Expr::String(text) => StringExpr::Const(text),
            Expr::Num(NumExpr::Var(name)) => StringExpr::Var(name),
            _ => return Err("length requires a string variable or literal".to_owned()),
        };
        Ok(Expr::Num(NumExpr::StringLength(Box::new(text))))
    }

    fn parse_primary(&mut self) -> Result<Expr, String> {
        match self.next() {
            Token::Text(value) => Ok(Expr::String(value)),
            Token::Decimal(text) => Ok(Expr::Num(NumExpr::Decimal(text))),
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

/// Closed, nonrecursive formula definitions scoped to a single function.
#[derive(Default)]
pub struct Predicates(std::collections::BTreeMap<String, (Vec<String>, Vec<Token>)>);

fn arguments(tokens: &[Token]) -> Result<(Vec<&[Token]>, usize), String> {
    let mut args = Vec::new();
    let mut depth = 0;
    let mut start = 0;
    for (i, t) in tokens.iter().enumerate() {
        match t {
            Token::Op("(") => depth += 1,
            Token::Op(")") if depth == 0 => {
                args.push(&tokens[start..i]);
                return Ok((args, i + 1));
            }
            Token::Op(")") => depth -= 1,
            Token::Op(",") if depth == 0 => {
                args.push(&tokens[start..i]);
                start = i + 1;
            }
            _ => {}
        }
    }
    Err("unterminated specification call".to_owned())
}

impl Predicates {
    pub fn from_annotations(annotations: &[Annotation]) -> Result<Self, String> {
        let mut defs = Self::default();
        for ann in annotations.iter().filter(|a| a.kind == AnnotationKind::Predicate) {
            let (signature, body) =
                ann.text.split_once('=').ok_or("expected @predicate name(x) = formula")?;
            let tokens = tokenize(signature)?;
            let [Token::Ident(name), Token::Op("("), rest @ .., Token::Eof] = tokens.as_slice()
            else {
                return Err("expected predicate signature".to_owned());
            };
            let (args, end) = arguments(rest)?;
            if end != rest.len()
                || matches!(name.as_str(), "old" | "forall" | "exists" | "true" | "false")
                || defs.0.contains_key(name)
            {
                return Err("invalid or duplicate predicate".to_owned());
            }
            let mut params = Vec::new();
            for arg in args {
                let [Token::Ident(id)] = arg else {
                    return Err("expected predicate parameter".to_owned());
                };
                if params.contains(id) || matches!(id.as_str(), "true" | "false" | "old") {
                    return Err("invalid predicate parameter".to_owned());
                }
                params.push(id.clone());
            }
            let mut body = tokenize(body)?;
            body.pop();
            if body.iter().any(|t|matches!(t,Token::Ident(id) if !params.contains(id) && !matches!(id.as_str(),"true"|"false"))) {
                return Err("predicate cannot capture variables".to_owned());
            }
            let mut parser = Parser::new(body.clone());
            as_bool(parser.parse_iff()?)?;
            if !parser.at_end() || params.iter().any(|p| !body.contains(&Token::Ident(p.clone()))) {
                return Err("invalid predicate body or unused parameter".to_owned());
            }
            defs.0.insert(name.clone(), (params, body));
        }
        Ok(defs)
    }

    fn expand(
        &self,
        tokens: &[Token],
        depth: usize,
        fuel: &mut usize,
    ) -> Result<Vec<Token>, String> {
        if depth > 16 {
            return Err("specification nesting limit".to_owned());
        }
        let mut out = Vec::new();
        let mut pos = 0;
        while pos < tokens.len() {
            let t = &tokens[pos];
            pos += 1;
            *fuel = fuel.checked_sub(1).ok_or("specification expansion limit")?;
            let Token::Ident(name) = t else {
                out.push(t.clone());
                continue;
            };
            if tokens.get(pos) != Some(&Token::Op("(")) || name == "old" {
                out.push(t.clone());
                continue;
            }
            let (args, consumed) = arguments(&tokens[pos + 1..])?;
            pos += consumed + 1;
            out.push(Token::Op("("));
            if matches!(name.as_str(), "forall" | "exists") {
                let [[Token::Ident(id)], [Token::Number(lo)], [Token::Number(hi)], body] =
                    args.as_slice()
                else {
                    return Err("expected forall(i, lower, upper, condition) with literal bounds"
                        .to_owned());
                };
                if hi < lo
                    || hi - lo > 256
                    || body.is_empty()
                    || matches!(id.as_str(), "old" | "true" | "false" | "result")
                {
                    return Err("invalid quantifier range or binder".to_owned());
                }
                let all = name == "forall";
                let mut terms = Vec::new();
                // Check the body even for a vacuous quantifier.
                for n in (*lo..*hi).chain((hi == lo).then_some(*lo)) {
                    let instantiated = body
                        .iter()
                        .enumerate()
                        .map(|(i, t)| {
                            if matches!(t,Token::Ident(found) if found==id)
                                && (i == 0 || body[i - 1] != Token::Op("."))
                            {
                                Token::Number(n)
                            } else {
                                t.clone()
                            }
                        })
                        .collect::<Vec<_>>();
                    let mut term = self.expand(&instantiated, depth + 1, fuel)?;
                    if hi == lo {
                        term.push(Token::Eof);
                        let mut parser = Parser::new(term);
                        as_bool(parser.parse_iff()?)?;
                        if !parser.at_end() {
                            return Err("invalid quantified body".to_owned());
                        }
                        out.push(Token::Ident(if all { "true" } else { "false" }.to_owned()));
                    } else {
                        terms.push(term);
                    }
                }
                balanced_terms(&terms, if all { "&&" } else { "||" }, &mut out);
            } else {
                let (params, body) = self.0.get(name).ok_or("unknown predicate in contract")?;
                if args.len() != params.len() {
                    return Err("wrong predicate arity".to_owned());
                }
                for part in body {
                    if let Token::Ident(id) = part
                        && let Some(i) = params.iter().position(|p| p == id)
                    {
                        out.push(Token::Op("("));
                        out.extend(self.expand(args[i], depth + 1, fuel)?);
                        out.push(Token::Op(")"));
                    } else {
                        *fuel = fuel.checked_sub(1).ok_or("specification expansion limit")?;
                        out.push(part.clone());
                    }
                }
            }
            out.push(Token::Op(")"));
        }
        Ok(out)
    }
}

fn balanced_terms(terms: &[Vec<Token>], op: &'static str, out: &mut Vec<Token>) {
    if terms.is_empty() {
        return;
    }
    out.push(Token::Op("("));
    if let [term] = terms {
        out.extend_from_slice(term);
    } else {
        let (a, b) = terms.split_at(terms.len() / 2);
        balanced_terms(a, op, out);
        out.push(Token::Op(op));
        balanced_terms(b, op, out);
    }
    out.push(Token::Op(")"));
}
