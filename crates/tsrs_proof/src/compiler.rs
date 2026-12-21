//! Integration with the normal `tsrs` checker and emitter.
//!
//! The proof front end still lowers its own small subset, but the code it
//! produces is checked and emitted by the normal compiler pipeline.  The
//! virtual file system keeps the proof command independent of the working
//! directory and of any `tsconfig.json` on disk.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use std::sync::{Arc, Mutex};

use tsrs_ast::Diagnostic;
use tsrs_compiler::{
    Context, EmitOptions, ProgramOptions, WriteFileData, new_compiler_host, new_program,
};
use tsrs_core::P;
use tsrs_tsoptions::{self as tsoptions, ParseConfigHost};
use tsrs_vfs::{FS, bundled, vfstest};

const VIRTUAL_DIR: &str = "/proof";
const TARGETS: &[&str] = &[
    "es5", "es6", "es2015", "es2016", "es2017", "es2018", "es2019", "es2020", "es2021", "es2022",
    "es2023", "es2024", "es2025", "es2026", "esnext",
];
const MODULES: &[&str] = &[
    "commonjs", "amd", "system", "umd", "es6", "es2015", "es2020", "es2022", "esnext", "node16",
    "node18", "node20", "nodenext", "preserve",
];

/// Compiler options used for the virtual proof compilation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProofCompilerOptions {
    pub strict: bool,
    pub target: String,
    pub module: String,
    pub lib: Vec<String>,
    /// Project-relative path of the virtual input file (forward slashes).
    pub file_path: String,
}

impl Default for ProofCompilerOptions {
    fn default() -> Self {
        ProofCompilerOptions {
            strict: true,
            target: "esnext".to_owned(),
            module: "esnext".to_owned(),
            lib: vec!["esnext".to_owned()],
            file_path: "input.ts".to_owned(),
        }
    }
}

impl ProofCompilerOptions {
    pub fn validate(&self) -> Result<(), String> {
        if self.target.is_empty() {
            return Err("proof compiler target must not be empty".to_owned());
        }
        if !TARGETS.contains(&self.target.as_str()) {
            return Err(format!(
                "unknown proof compiler target {:?}; expected one of {}",
                self.target,
                TARGETS.join(", ")
            ));
        }
        if self.module.is_empty() {
            return Err("proof compiler module must not be empty".to_owned());
        }
        if !MODULES.contains(&self.module.as_str()) {
            return Err(format!(
                "unknown proof compiler module {:?}; expected one of {}",
                self.module,
                MODULES.join(", ")
            ));
        }
        if self.lib.is_empty() || self.lib.iter().any(String::is_empty) {
            return Err("proof compiler lib entries must not be empty".to_owned());
        }
        validate_project_relative_path(&self.file_path)
    }

    fn virtual_file_path(&self) -> String {
        format!("{VIRTUAL_DIR}/{}", self.file_path)
    }

    fn config_path() -> String {
        format!("{VIRTUAL_DIR}/tsconfig.json")
    }
}

fn validate_project_relative_path(path: &str) -> Result<(), String> {
    if path.is_empty()
        || path == "tsconfig.json"
        || path.starts_with('/')
        || path.contains('\\')
        || path.contains(':')
        || path.split('/').any(|part| part.is_empty() || part == "." || part == "..")
    {
        return Err(format!(
            "proof compiler file path {path:?} must be a safe project-relative path"
        ));
    }
    Ok(())
}

fn json_string(value: &str) -> String {
    let mut escaped = String::from("\"");
    for character in value.chars() {
        match character {
            '"' => escaped.push_str("\\\""),
            '\\' => escaped.push_str("\\\\"),
            '\n' => escaped.push_str("\\n"),
            '\r' => escaped.push_str("\\r"),
            '\t' => escaped.push_str("\\t"),
            character if (character as u32) < 0x20 => {
                let _ = write!(escaped, "\\u{:04x}", character as u32);
            }
            character => escaped.push(character),
        }
    }
    escaped.push('"');
    escaped
}

struct ProofParseConfigHost {
    fs: Arc<dyn FS>,
}

impl ParseConfigHost for ProofParseConfigHost {
    fn fs(&self) -> &dyn FS {
        &*self.fs
    }

    fn get_current_directory(&self) -> &'static str {
        VIRTUAL_DIR
    }
}

fn virtual_fs(source: &str, emit: bool, options: &ProofCompilerOptions) -> Arc<dyn FS> {
    let out_dir = if emit { r#","outDir":"out""# } else { "" };
    let lib = options.lib.iter().map(|entry| json_string(entry)).collect::<Vec<_>>().join(",");
    let files = json_string(&options.file_path);
    let config = format!(
        r#"{{"compilerOptions":{{"strict":{},"target":{},"module":{},"lib":[{}],"noEmit":{no_emit}{out_dir}}},"files":[{files}]}}"#,
        options.strict,
        json_string(&options.target),
        json_string(&options.module),
        lib,
        no_emit = if emit { "false" } else { "true" },
    );
    let virtual_file = options.virtual_file_path();
    let virtual_config = ProofCompilerOptions::config_path();
    let files = [(virtual_file.as_str(), source), (virtual_config.as_str(), config.as_str())];
    Arc::new(bundled::wrap_fs(vfstest::from_map(files, true)))
}

fn format_diagnostic(file_name: &str, source: &str, diagnostic: &Diagnostic) -> String {
    let pos = diagnostic.pos().unwrap_or(0);
    let line_starts = tsrs_core::compute_ecma_line_starts(source);
    let (line, _) = tsrs_core::position_to_line_and_byte_offset(pos, &line_starts);
    let line_start = line_starts.get(line).copied().unwrap_or(0) as usize;
    let end = (pos as usize).min(source.len());
    let prefix = source.get(line_start..end).unwrap_or("");
    let column = tsrs_core::utf16_len(prefix) as usize;
    let message = diagnostic.localize();
    let line = line + 1;
    let column = column + 1;
    let code = diagnostic.code();
    format!("{file_name}({line},{column}): error TS{code}: {message}")
}

fn format_diagnostics(file_name: &str, source: &str, diagnostics: &[P<Diagnostic>]) -> Vec<String> {
    diagnostics.iter().map(|diagnostic| format_diagnostic(file_name, source, diagnostic)).collect()
}

struct ProgramGuard(&'static tsrs_compiler::Program);

impl ProgramGuard {
    fn program(&self) -> &'static tsrs_compiler::Program {
        self.0
    }
}

impl Drop for ProgramGuard {
    fn drop(&mut self) {
        // SAFETY: the guard owns a one-shot program created by `new_program`;
        // no reference derived from it is used after the guard is dropped.
        unsafe { tsrs_compiler::free_unshared_program(self.0) };
    }
}

fn build_program(
    source: &str,
    emit: bool,
    options: &ProofCompilerOptions,
) -> Result<(ProgramGuard, P<tsrs_ast::SourceFile>), String> {
    options.validate()?;
    let virtual_file = options.virtual_file_path();
    let virtual_config = ProofCompilerOptions::config_path();
    let fs = virtual_fs(source, emit, options);
    let host =
        new_compiler_host(VIRTUAL_DIR, Arc::clone(&fs), &bundled::lib_path(), None, None, None);
    let config_host = ProofParseConfigHost { fs };
    let (parsed, errors) = tsoptions::get_parsed_command_line_of_config_file(
        &virtual_config,
        None,
        None,
        &config_host,
        None,
    );
    if !errors.is_empty() {
        let messages: Vec<String> = errors
            .iter()
            .map(|diagnostic| format!("error TS{}: {}", diagnostic.code(), diagnostic.localize()))
            .collect();
        return Err(messages.join("\n"));
    }
    let parsed =
        parsed.ok_or_else(|| "cannot parse the proof compiler configuration".to_owned())?;
    let program = new_program(&Context::default(), ProgramOptions::new(P::new(parsed), host))
        .map_err(|error| format!("cannot create the proof compiler program: {error}"))?;
    let guard = ProgramGuard(program);
    program.bind_source_files();
    let file = program
        .get_source_file(&virtual_file)
        .ok_or_else(|| "the proof compiler did not load the input file".to_owned())?;
    Ok((guard, file))
}

fn virtual_project_fs(files: &[(String, String)], options: &ProofCompilerOptions) -> Arc<dyn FS> {
    let lib = options.lib.iter().map(|entry| json_string(entry)).collect::<Vec<_>>().join(",");
    let file_entries =
        files.iter().map(|(path, _)| json_string(path)).collect::<Vec<_>>().join(",");
    let config = format!(
        r#"{{"compilerOptions":{{"strict":{},"target":{},"module":{},"lib":[{}],"noEmit":true}},"files":[{file_entries}]}}"#,
        options.strict,
        json_string(&options.target),
        json_string(&options.module),
        lib,
    );
    let mut entries: Vec<(String, String)> = files
        .iter()
        .map(|(path, source)| (format!("{VIRTUAL_DIR}/{path}"), source.clone()))
        .collect();
    entries.push((ProofCompilerOptions::config_path(), config));
    let fs = vfstest::from_map(entries, true);
    Arc::new(bundled::wrap_fs(fs))
}

/// Type-check a multi-file proof project with the normal checker and expose
/// its checked source files to lowering.
pub fn with_checked_project_sources<T>(
    files: &[(String, String)],
    entry: &str,
    options: &ProofCompilerOptions,
    f: impl FnOnce(&BTreeMap<String, P<tsrs_ast::SourceFile>>) -> Result<T, String>,
) -> Result<T, String> {
    options.validate()?;
    let mut seen = BTreeSet::new();
    for (path, _) in files {
        validate_project_relative_path(path)?;
        if !seen.insert(path.clone()) {
            return Err(format!("duplicate project file {path:?}"));
        }
    }
    if !seen.contains(entry) {
        return Err(format!("project entry {entry:?} is not one of the project files"));
    }
    let fs = virtual_project_fs(files, options);
    let host =
        new_compiler_host(VIRTUAL_DIR, Arc::clone(&fs), &bundled::lib_path(), None, None, None);
    let config_host = ProofParseConfigHost { fs };
    let (parsed, errors) = tsoptions::get_parsed_command_line_of_config_file(
        &ProofCompilerOptions::config_path(),
        None,
        None,
        &config_host,
        None,
    );
    if !errors.is_empty() {
        let messages: Vec<String> = errors
            .iter()
            .map(|diagnostic| format!("error TS{}: {}", diagnostic.code(), diagnostic.localize()))
            .collect();
        return Err(messages.join("\n"));
    }
    let parsed =
        parsed.ok_or_else(|| "cannot parse the proof compiler configuration".to_owned())?;
    let program = new_program(&Context::default(), ProgramOptions::new(P::new(parsed), host))
        .map_err(|error| format!("cannot create the proof compiler program: {error}"))?;
    let _guard = ProgramGuard(program);
    program.bind_source_files();
    let mut source_files = BTreeMap::new();
    for (path, _) in files {
        let file = program
            .get_source_file(&format!("{VIRTUAL_DIR}/{path}"))
            .ok_or_else(|| format!("the proof compiler did not load project file {path:?}"))?;
        source_files.insert(path.clone(), file);
    }
    let ctx = Context::default();
    let mut diagnostics = Vec::new();
    for (path, _) in files {
        let file = source_files[path];
        let mut file_diagnostics = program.get_syntactic_diagnostics(&ctx, Some(file));
        file_diagnostics.extend(program.get_semantic_diagnostics(&ctx, Some(file)));
        diagnostics.extend(format_diagnostics(path, file.text(), &file_diagnostics));
    }
    if !diagnostics.is_empty() {
        return Err(diagnostics.join("\n"));
    }
    f(&source_files)
}

/// Type-check a source string with the normal `tsrs` checker.
///
/// Returns formatted diagnostics; an empty vector means the source is valid
/// TypeScript under the proof compiler's options.
pub fn check_source(file_name: &str, source: &str) -> Result<Vec<String>, String> {
    check_source_with_options(file_name, source, &ProofCompilerOptions::default())
}

/// Type-check a source string with explicit proof compiler options.
pub fn check_source_with_options(
    file_name: &str,
    source: &str,
    options: &ProofCompilerOptions,
) -> Result<Vec<String>, String> {
    let (guard, file) = build_program(source, false, options)?;
    let program = guard.program();
    let ctx = Context::default();
    let mut diagnostics = program.get_syntactic_diagnostics(&ctx, Some(file));
    diagnostics.extend(program.get_semantic_diagnostics(&ctx, Some(file)));
    Ok(format_diagnostics(file_name, file.text(), &diagnostics))
}

/// Check a source string with the normal `tsrs` checker and lower the checked
/// `SourceFile` in one compiler program, reusing the same source identity.
pub fn with_checked_source<T>(
    file_name: &str,
    source: &str,
    f: impl FnOnce(P<tsrs_ast::SourceFile>) -> Result<T, String>,
) -> Result<T, String> {
    with_checked_source_options(file_name, source, &ProofCompilerOptions::default(), f)
}

/// Check and lower a source string using explicit proof compiler options.
pub fn with_checked_source_options<T>(
    file_name: &str,
    source: &str,
    options: &ProofCompilerOptions,
    f: impl FnOnce(P<tsrs_ast::SourceFile>) -> Result<T, String>,
) -> Result<T, String> {
    let (guard, file) = build_program(source, false, options)?;
    let program = guard.program();
    let ctx = Context::default();
    let mut diagnostics = program.get_syntactic_diagnostics(&ctx, Some(file));
    diagnostics.extend(program.get_semantic_diagnostics(&ctx, Some(file)));
    if !diagnostics.is_empty() {
        return Err(format_diagnostics(file_name, file.text(), &diagnostics).join("\n"));
    }
    f(file)
}

/// Emit JavaScript for a source string with the normal `tsrs` emitter.
pub fn emit_js(file_name: &str, source: &str) -> Result<String, String> {
    emit_js_with_options(file_name, source, &ProofCompilerOptions::default())
}

/// Emit JavaScript for a source string with explicit proof compiler options.
pub fn emit_js_with_options(
    file_name: &str,
    source: &str,
    options: &ProofCompilerOptions,
) -> Result<String, String> {
    let (guard, file) = build_program(source, true, options)?;
    let program = guard.program();
    let ctx = Context::default();
    let mut diagnostics = program.get_syntactic_diagnostics(&ctx, Some(file));
    diagnostics.extend(program.get_semantic_diagnostics(&ctx, Some(file)));
    if !diagnostics.is_empty() {
        return Err(format_diagnostics(file_name, file.text(), &diagnostics).join("\n"));
    }
    let captured: Arc<Mutex<Option<String>>> = Arc::new(Mutex::new(None));
    let captured_for_write = Arc::clone(&captured);
    let write_file =
        move |path: &str, text: &str, _data: &mut WriteFileData| -> Result<(), String> {
            if std::path::Path::new(path)
                .extension()
                .is_some_and(|extension| extension.eq_ignore_ascii_case("js"))
            {
                *captured_for_write
                    .lock()
                    .map_err(|_| "the proof emitter lock was poisoned".to_owned())? =
                    Some(text.to_owned());
            }
            Ok(())
        };
    let options = EmitOptions {
        target_source_files: Some(vec![file]),
        write_file: Some(&write_file),
        ..Default::default()
    };
    let result = program
        .emit(&ctx, &options)
        .ok_or_else(|| "the normal emitter was cancelled".to_owned())?;
    if !result.diagnostics.is_empty() {
        return Err(format_diagnostics(file_name, file.text(), &result.diagnostics).join("\n"));
    }
    let javascript = captured
        .lock()
        .map_err(|_| "the proof emitter lock was poisoned".to_owned())?
        .clone()
        .ok_or_else(|| "the normal emitter produced no JavaScript".to_owned())?;
    Ok(javascript)
}
