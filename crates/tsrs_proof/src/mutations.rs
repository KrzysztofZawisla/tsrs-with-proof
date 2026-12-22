//! Source-level mutations are rechecked by the TypeScript frontend. No
//! mutated code is ever written, imported or evaluated.
use crate::analysis::Quality;
use crate::compiler::{
    ProofCompilerOptions, with_checked_project_sources, with_checked_source_options,
};
use crate::ir::{Arithmetic, Function, Program, Stmt};
use crate::vc::Mode;
use crate::verify::ProjectFile;
use std::ops::Range;
use tsrs_ast::{Kind, Node, SourceFile};
use tsrs_core::P;

struct Edit {
    range: Range<usize>,
    replacement: String,
    label: String,
}
fn visit(n: P<Node>, add: &mut impl FnMut(P<Node>, &str, &str)) {
    match n.kind() {
        Kind::ExpressionStatement => {
            let e = n.as_expression_statement().expression();
            if matches!(e.kind(), Kind::BinaryExpression | Kind::CallExpression) {
                add(n, "{}", "omit effect");
            }
        }
        Kind::TrueKeyword => add(n, "false", "flip boolean"),
        Kind::FalseKeyword => add(n, "true", "flip boolean"),
        Kind::BinaryExpression => {
            let e = n.as_binary_expression();
            let op = e.operator_token();
            match op.kind() {
                Kind::GreaterThanToken => add(op, ">=", "include boundary"),
                Kind::LessThanToken => add(op, "<=", "include boundary"),
                Kind::GreaterThanEqualsToken => add(op, ">", "exclude boundary"),
                Kind::LessThanEqualsToken => add(op, "<", "exclude boundary"),
                Kind::EqualsToken
                    if matches!(
                        e.left().kind(),
                        Kind::PropertyAccessExpression | Kind::ElementAccessExpression
                    ) =>
                {
                    add(e.right(), "null", "clear slot");
                }
                _ => {}
            }
        }
        Kind::NumericLiteral => add(n, "0", "zero literal"),
        _ => {}
    }
    n.for_each_child(&mut |c| {
        visit(c, add);
        false
    });
}
fn sites(file: P<SourceFile>, f: &Function) -> Vec<Edit> {
    let mut edits = vec![];
    let span = |n: P<Node>| {
        tsrs_scanner::get_token_pos_of_node(n, file, false) as usize
            ..n.end().source_offset().unwrap_or(0) as usize
    };
    let Some(body) = file
        .statements
        .nodes()
        .iter()
        .find(|n| n.kind() == Kind::FunctionDeclaration && span(**n).start == f.span.start as usize)
        .and_then(|n| n.as_function_declaration().body())
    else {
        return edits;
    };
    visit(body, &mut |node, replacement, reason| {
        let range = span(node);
        if edits.len() >= 8
            || file.text().get(range.clone()).is_none_or(|s| s == replacement || s.contains('@'))
        {
            return;
        }
        let (line, col) =
            tsrs_scanner::get_ecma_line_and_utf16_character_of_position(&*file, range.start as u32);
        edits.push(Edit {
            range,
            replacement: replacement.to_owned(),
            label: format!("{reason} at {}:{}", line + 1, col + 1),
        });
    });
    edits
}
fn compile(
    files: &[ProjectFile],
    entry: Option<&str>,
    opts: &ProofCompilerOptions,
) -> Result<Program, String> {
    if let Some(root) = entry {
        let sources = files.iter().map(|f| (f.path.clone(), f.source.clone())).collect::<Vec<_>>();
        with_checked_project_sources(&sources, root, opts, |sources| {
            crate::lower::lower_module_project(sources, root).map(|p| p.0)
        })
    } else {
        with_checked_source_options(
            &files[0].path,
            &files[0].source,
            opts,
            crate::lower::lower_source_file,
        )
    }
}
fn clauses(f: &Function) -> Vec<&str> {
    f.collection_query
        .iter()
        .flatten()
        .flat_map(|q| q.lines().filter(|s| s.starts_with(";@contract ")))
        .collect()
}
pub fn probe(
    q: &mut Quality,
    p: &Program,
    files: &[ProjectFile],
    entry: Option<&str>,
    opts: &ProofCompilerOptions,
    mode: Mode,
) {
    for f in &p.functions {
        if f.arithmetic != Arithmetic::Collections
            && !f.is_async
            && !f.body.iter().any(|s| matches!(s, Stmt::While { .. }))
        {
            continue;
        }
        let Some(ev) = q.functions.get_mut(&f.name) else { continue };
        if ev.mutations.is_empty() {
            continue;
        }
        let Some(index) = files
            .iter()
            .position(|file| f.module_path.as_ref().is_none_or(|path| *path == file.path))
        else {
            continue;
        };
        let file = &files[index];
        let edits = if let Some(root) = entry {
            let sources =
                files.iter().map(|f| (f.path.clone(), f.source.clone())).collect::<Vec<_>>();
            with_checked_project_sources(&sources, root, opts, |map| {
                map.get(&file.path)
                    .map(|source| sites(*source, f))
                    .ok_or_else(|| "missing source".to_owned())
            })
        } else {
            with_checked_source_options(&file.path, &file.source, opts, |source| {
                Ok(sites(source, f))
            })
        };
        let Ok(edits) = edits else { continue };
        if !edits.is_empty() {
            ev.mutations.remove("analysis");
        }
        for edit in edits {
            let mut copy = files.to_vec();
            let source = &mut copy[index].source;
            if source.get(edit.range.clone()).is_none() {
                continue;
            }
            source.replace_range(edit.range, &edit.replacement);
            let verdict = match compile(&copy, entry, opts) {
                Ok(program) => match program.functions.iter().find(|g| g.name == f.name) {
                    Some(g) if clauses(f) == clauses(g) => {
                        crate::smt::mutation_result(f, g, &program, mode)
                    }
                    _ => "inconclusive: changed contract".into(),
                },
                Err(_) => "invalid or unsupported mutant".into(),
            };
            ev.mutations.insert(edit.label, verdict);
        }
    }
}
