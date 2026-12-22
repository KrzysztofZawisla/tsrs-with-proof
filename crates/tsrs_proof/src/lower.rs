//! Lower a small TypeScript subset into [`crate::ir`].
//!
//! The lowering is a trusted front end, just like Rattle's source-to-MIR
//! lowering: proofs are about the IR produced here.

mod collections;
mod finite;
mod heap;
mod protocol;

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use sha2::{Digest, Sha256};
use tsrs_ast::{
    ExternalModuleIndicatorOptions, Kind, ModifierFlags, Node, OuterExpressionKinds, SourceFile,
    SourceFileParseOptions, is_async_function, skip_outer_expressions, skip_type_parentheses,
};
use tsrs_core::tspath::Path;
use tsrs_core::{P, ScriptKind};
use tsrs_parser::parse_source_file;

use crate::contracts::{
    Annotation, AnnotationKind, annotations_for_node, line_number_at, parse_num,
};
use crate::ir::{
    BoolExpr, CmpOp, Expr, Function, NumExpr, Param, Program, ScalarLiteral, SourceSpan,
    StaticOperand, Stmt, StringExpr, Type,
};
use crate::names::NameAllocator;

struct Signature {
    has_exception_contract: bool,
    is_async: bool,
    return_type: Type,
}

#[derive(Clone, Copy)]
struct Binding {
    ty: Option<Type>,
    initialized: bool,
}

struct Types<'a> {
    predicates: crate::contracts::Predicates,
    ghosts: std::cell::RefCell<Vec<BTreeMap<String, NumExpr>>>,
    arithmetic: crate::ir::Arithmetic,
    heap_refs: std::cell::RefCell<Vec<BTreeMap<String, String>>>,
    microtasks: std::cell::RefCell<protocol::Microtasks>,
    handles: std::cell::RefCell<Vec<BTreeMap<String, protocol::Handle>>>,
    heap: std::cell::RefCell<Option<heap::Heap>>,
    functions: &'a BTreeMap<String, Signature>,
    call_aliases: &'a BTreeMap<String, String>,
    namespaces: &'a BTreeMap<String, BTreeMap<String, String>>,
    file: P<SourceFile>,
    scopes: std::cell::RefCell<Vec<BTreeMap<String, Binding>>>,
    record_shapes: std::cell::RefCell<Vec<BTreeMap<String, BTreeMap<String, Type>>>>,
    record_fields: std::cell::RefCell<Vec<BTreeMap<String, BTreeMap<String, (String, Type)>>>>,
    record_order: std::cell::RefCell<Vec<BTreeMap<String, Vec<String>>>>,
    map_entries: std::cell::RefCell<Vec<BTreeMap<String, BTreeMap<String, (String, Type)>>>>,
    set_entries: std::cell::RefCell<Vec<BTreeMap<String, BTreeSet<String>>>>,
    tuple_elements: std::cell::RefCell<Vec<BTreeMap<String, Vec<(String, Type)>>>>,
    aliased: std::cell::RefCell<BTreeSet<String>>,
    rebound: std::cell::RefCell<BTreeSet<String>>,
    catches: std::cell::RefCell<Vec<String>>,
    targets: std::cell::RefCell<Vec<(Vec<String>, Kind)>>,
    fresh: std::cell::RefCell<NameAllocator>,
}

impl<'a> Types<'a> {
    fn new(
        functions: &'a BTreeMap<String, Signature>,
        call_aliases: &'a BTreeMap<String, String>,
        namespaces: &'a BTreeMap<String, BTreeMap<String, String>>,
        params: &[Param],
        file: P<SourceFile>,
        used: BTreeSet<String>,
    ) -> Types<'a> {
        let mut initial = BTreeMap::new();
        for param in params {
            initial.insert(param.name.clone(), Binding { ty: Some(param.ty), initialized: true });
        }
        Types {
            predicates: crate::contracts::Predicates::default(),
            ghosts: std::cell::RefCell::default(),
            arithmetic: crate::ir::Arithmetic::Kernel,
            heap_refs: std::cell::RefCell::new(vec![BTreeMap::new()]),
            microtasks: std::cell::RefCell::default(),
            handles: std::cell::RefCell::new(vec![BTreeMap::new()]),
            heap: std::cell::RefCell::default(),
            functions,
            call_aliases,
            namespaces,
            file,
            scopes: std::cell::RefCell::new(vec![initial]),
            record_shapes: std::cell::RefCell::new(vec![BTreeMap::new()]),
            record_fields: std::cell::RefCell::new(vec![BTreeMap::new()]),
            record_order: std::cell::RefCell::new(vec![BTreeMap::new()]),
            map_entries: std::cell::RefCell::new(vec![BTreeMap::new()]),
            set_entries: std::cell::RefCell::new(vec![BTreeMap::new()]),
            tuple_elements: std::cell::RefCell::new(vec![BTreeMap::new()]),
            aliased: std::cell::RefCell::default(),
            rebound: std::cell::RefCell::default(),
            targets: std::cell::RefCell::default(),
            catches: std::cell::RefCell::default(),
            fresh: std::cell::RefCell::new(NameAllocator::new(used)),
        }
    }

    fn annotations(&self, node: P<Node>) -> Vec<Annotation> {
        annotations_for_node(self.file, node)
    }

    fn first_code_offset(&self, node: P<Node>) -> u32 {
        tsrs_scanner::get_token_pos_of_node(node, self.file, false)
    }

    fn span(&self, node: P<Node>) -> SourceSpan {
        source_span(self.file, node)
    }

    fn fresh(&self, base: &str) -> String {
        self.fresh.borrow_mut().fresh(base)
    }

    fn resolve_call_name(&self, name: &str) -> String {
        self.call_aliases.get(name).cloned().unwrap_or_else(|| name.to_owned())
    }

    fn lookup(&self, name: &str) -> Option<Type> {
        let scopes = self.scopes.borrow();
        for scope in scopes.iter().rev() {
            if let Some(binding) = scope.get(name) {
                return binding.initialized.then_some(binding.ty).flatten();
            }
        }
        None
    }

    fn is_bound(&self, name: &str) -> bool {
        self.scopes.borrow().iter().rev().any(|scope| scope.contains_key(name))
    }

    fn predeclare(&self, name: &str) -> Result<(), String> {
        if let Some(scope) = self.scopes.borrow_mut().last_mut() {
            if scope.contains_key(name) {
                return Err(format!("duplicate declaration of {name}"));
            }
            scope.insert(name.to_owned(), Binding { ty: None, initialized: false });
        }
        Ok(())
    }

    fn is_uninitialized(&self, name: &str) -> bool {
        let scopes = self.scopes.borrow();
        for scope in scopes.iter().rev() {
            if let Some(binding) = scope.get(name) {
                return !binding.initialized;
            }
        }
        false
    }

    fn ensure_initialized(&self, name: &str) -> Result<(), String> {
        if self.is_uninitialized(name) {
            return Err(format!("variable {name} is used before its declaration"));
        }
        Ok(())
    }

    fn declare(&self, name: &str, ty: Type) {
        if let Some(scope) = self.scopes.borrow_mut().last_mut() {
            scope.insert(name.to_owned(), Binding { ty: Some(ty), initialized: true });
        }
    }

    fn declare_record(
        &self,
        name: &str,
        shape: BTreeMap<String, Type>,
        fields: BTreeMap<String, (String, Type)>,
        order: Vec<String>,
    ) {
        self.declare(name, Type::Record);
        if let Some(scope) = self.record_shapes.borrow_mut().last_mut() {
            scope.insert(name.to_owned(), shape);
        }
        if let Some(scope) = self.record_fields.borrow_mut().last_mut() {
            scope.insert(name.to_owned(), fields);
        }
        if let Some(scope) = self.record_order.borrow_mut().last_mut() {
            scope.insert(name.to_owned(), order);
        }
    }

    fn record_scope_index(&self, name: &str) -> Option<usize> {
        let scopes = self.scopes.borrow();
        for (index, scope) in scopes.iter().enumerate().rev() {
            if let Some(binding) = scope.get(name) {
                return (binding.initialized && binding.ty == Some(Type::Record)).then_some(index);
            }
        }
        None
    }

    fn record_field(&self, name: &str, field: &str) -> Option<Type> {
        let index = self.record_scope_index(name)?;
        let shapes = self.record_shapes.borrow();
        shapes.get(index)?.get(name)?.get(field).copied()
    }

    fn record_shape(&self, name: &str) -> Option<BTreeMap<String, Type>> {
        let index = self.record_scope_index(name)?;
        let shapes = self.record_shapes.borrow();
        shapes.get(index)?.get(name).cloned()
    }

    fn record_field_binding(&self, name: &str, field: &str) -> Option<(String, Type)> {
        let index = self.record_scope_index(name)?;
        let fields = self.record_fields.borrow();
        fields.get(index)?.get(name)?.get(field).cloned()
    }

    fn record_keys(&self, name: &str) -> Option<Vec<String>> {
        let index = self.record_scope_index(name)?;
        self.record_order.borrow().get(index)?.get(name).cloned()
    }

    // Each allocation has at least one field with a globally fresh binding.
    fn allocation(&self, name: &str) -> Option<String> {
        let index = self.record_scope_index(name)?;
        Some(self.record_fields.borrow().get(index)?.get(name)?.first_key_value()?.1.0.clone())
    }

    fn declare_map(&self, name: &str, entries: BTreeMap<String, (String, Type)>) {
        self.declare(name, Type::Record);
        if let Some(scope) = self.map_entries.borrow_mut().last_mut() {
            scope.insert(name.to_owned(), entries);
        }
    }

    fn declare_set(&self, name: &str, keys: BTreeSet<String>) {
        self.declare(name, Type::Record);
        if let Some(scope) = self.set_entries.borrow_mut().last_mut() {
            scope.insert(name.to_owned(), keys);
        }
    }

    fn map_scope_index(&self, name: &str) -> Option<usize> {
        let scopes = self.scopes.borrow();
        for (index, scope) in scopes.iter().enumerate().rev() {
            if let Some(binding) = scope.get(name) {
                let maps = self.map_entries.borrow();
                let is_map = binding.initialized
                    && binding.ty == Some(Type::Record)
                    && maps.get(index).is_some_and(|scope| scope.contains_key(name));
                return is_map.then_some(index);
            }
        }
        None
    }

    fn set_scope_index(&self, name: &str) -> Option<usize> {
        let scopes = self.scopes.borrow();
        for (index, scope) in scopes.iter().enumerate().rev() {
            if let Some(binding) = scope.get(name) {
                let sets = self.set_entries.borrow();
                let is_set = binding.initialized
                    && binding.ty == Some(Type::Record)
                    && sets.get(index).is_some_and(|scope| scope.contains_key(name));
                return is_set.then_some(index);
            }
        }
        None
    }

    fn map_entry(&self, name: &str, key: &str) -> Option<(String, Type)> {
        let index = self.map_scope_index(name)?;
        self.map_entries.borrow().get(index)?.get(name)?.get(key).cloned()
    }

    fn is_map(&self, name: &str) -> bool {
        self.map_scope_index(name).is_some()
    }

    fn is_set(&self, name: &str) -> bool {
        self.set_scope_index(name).is_some()
    }

    fn map_has_key(&self, name: &str, key: &str) -> Option<bool> {
        let index = self.map_scope_index(name)?;
        Some(self.map_entries.borrow().get(index)?.get(name)?.contains_key(key))
    }

    fn map_size(&self, name: &str) -> Option<usize> {
        let index = self.map_scope_index(name)?;
        Some(self.map_entries.borrow().get(index)?.get(name)?.len())
    }

    fn set_has_key(&self, name: &str, key: &str) -> Option<bool> {
        let index = self.set_scope_index(name)?;
        Some(self.set_entries.borrow().get(index)?.get(name)?.contains(key))
    }

    fn set_size(&self, name: &str) -> Option<usize> {
        let index = self.set_scope_index(name)?;
        Some(self.set_entries.borrow().get(index)?.get(name)?.len())
    }

    fn declare_tuple(&self, name: &str, elements: Vec<(String, Type)>) {
        self.declare(name, Type::Record);
        if let Some(scope) = self.tuple_elements.borrow_mut().last_mut() {
            scope.insert(name.to_owned(), elements);
        }
    }

    fn tuple_bindings(&self, name: &str) -> Option<Vec<(String, Type)>> {
        let scopes = self.scopes.borrow();
        for (index, scope) in scopes.iter().enumerate().rev() {
            if let Some(binding) = scope.get(name) {
                if !(binding.initialized && binding.ty == Some(Type::Record)) {
                    return None;
                }
                return self.tuple_elements.borrow().get(index)?.get(name).cloned();
            }
        }
        None
    }

    fn is_tuple(&self, name: &str) -> bool {
        self.tuple_bindings(name).is_some()
    }

    fn push_scope(&self) {
        self.ghosts.borrow_mut().push(BTreeMap::new());
        self.heap_refs.borrow_mut().push(BTreeMap::new());
        self.handles.borrow_mut().push(BTreeMap::new());
        self.scopes.borrow_mut().push(BTreeMap::new());
        self.record_shapes.borrow_mut().push(BTreeMap::new());
        self.record_fields.borrow_mut().push(BTreeMap::new());
        self.record_order.borrow_mut().push(BTreeMap::new());
        self.map_entries.borrow_mut().push(BTreeMap::new());
        self.set_entries.borrow_mut().push(BTreeMap::new());
        self.tuple_elements.borrow_mut().push(BTreeMap::new());
    }

    fn pop_scope(&self) {
        self.ghosts.borrow_mut().pop();
        self.heap_refs.borrow_mut().pop();
        self.handles.borrow_mut().pop();
        self.scopes.borrow_mut().pop();
        self.record_shapes.borrow_mut().pop();
        self.record_fields.borrow_mut().pop();
        self.record_order.borrow_mut().pop();
        self.map_entries.borrow_mut().pop();
        self.set_entries.borrow_mut().pop();
        self.tuple_elements.borrow_mut().pop();
    }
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
    let source = source.strip_prefix('\u{FEFF}').unwrap_or(source);
    let file = parse_source_file(options, source, kind);
    lower_source_file(file)
}

/// Lower a source file that the normal `tsrs` parser has already produced.
pub fn lower_source_file(file: P<SourceFile>) -> Result<Program, String> {
    // Collect signatures first so forward calls obey the same await and typing
    // rules as calls to earlier declarations.
    let mut signatures = BTreeMap::new();
    let mut declarations = Vec::new();
    let mut default_function: Option<String> = None;
    let file_hash = source_hash(file.text());
    for statement in file.statements.nodes() {
        if is_literal_generator(*statement, file)? {
            continue;
        }
        if statement.kind() == Kind::FunctionDeclaration {
            let function = lower_header(*statement, file, &file_hash, false)?;
            let signature = Signature {
                has_exception_contract: function.no_throw || !function.signals.is_empty(),
                is_async: function.is_async,
                return_type: function.return_type,
            };
            if signatures.insert(function.name.clone(), signature).is_some() {
                return Err(format!("duplicate function {}", function.name));
            }
            if function.default {
                if let Some(existing) = &default_function {
                    return Err(format!(
                        "multiple default exports: {existing} and {}",
                        function.name
                    ));
                }
                default_function = Some(function.name.clone());
            }
            declarations.push((*statement, function));
        }
    }
    let call_aliases = BTreeMap::new();
    for statement in file.statements.nodes() {
        validate_await(
            *statement,
            &signatures,
            &call_aliases,
            &BTreeMap::new(),
            is_async_function(*statement),
            false,
        )?;
    }
    for statement in file.statements.nodes() {
        if is_data_declaration(*statement)? {
            continue;
        }
        if !matches!(
            statement.kind(),
            Kind::FunctionDeclaration | Kind::EmptyStatement | Kind::InterfaceDeclaration
        ) {
            return Err(format!(
                "unsupported top-level statement {:?}; only function declarations are supported",
                statement.kind()
            ));
        }
    }
    let mut functions = Vec::new();
    let identifiers = collect_identifiers(file);
    let namespaces = BTreeMap::new();
    for (node, mut function) in declarations {
        let Some(body) = node.as_function_declaration().body() else {
            return Err(format!("function {} has no body", function.name));
        };
        let mut types = Types::new(
            &signatures,
            &call_aliases,
            &namespaces,
            &function.params,
            file,
            identifiers.clone(),
        );
        types.arithmetic = function.arithmetic;
        function.body = proof_body(node, body, &mut types, &function)?;
        crate::vc::validate_contracts(&function)?;
        validate_restricted_calls(&function.body, &signatures, false)?;
        functions.push(function);
    }
    let program = Program { functions };
    crate::vc::validate_recursive_decreases(&program)?;
    Ok(program)
}

struct ModuleFunctionDecl {
    source_name: String,
    function: Function,
    node: P<Node>,
}

struct PendingImport {
    local_name: String,
    target_module: String,
    export_name: String,
}

enum PendingExport {
    Function(String),
    Reexport { module: String, export_name: String },
    Namespace(String),
}

struct ModuleAnalysis {
    path: String,
    file: P<SourceFile>,
    functions: Vec<ModuleFunctionDecl>,
    imports: Vec<PendingImport>,
    namespace_imports: Vec<(String, String)>,
    direct_exports: Vec<(String, String)>,
    reexports: Vec<(String, String, String)>,
    namespace_exports: Vec<(String, String)>,
    local_exports: Vec<(String, String)>,
    star_exports: Vec<String>,
}

fn module_specifier_text(node: P<Node>, path: &str) -> Result<String, String> {
    if node.kind() != Kind::StringLiteral {
        return Err(format!("module specifier in {path} must be a string literal"));
    }
    string_literal_value(node).ok_or_else(|| format!("invalid module specifier in {path}"))
}

fn resolve_module_specifier(
    importer: &str,
    specifier: &str,
    modules: &BTreeSet<String>,
) -> Result<String, String> {
    resolve_relative(importer, specifier, |candidate| modules.contains(candidate))
}

pub(crate) fn discover(
    root: &std::path::Path,
    files: &mut Vec<crate::verify::ProjectFile>,
) -> Result<(), String> {
    discover_from(
        files,
        |path| root.join(path).is_file(),
        |target| {
            let abs = root.join(target).canonicalize().map_err(|e| e.to_string())?;
            if !abs.starts_with(root) {
                return Err("dependency outside project root".into());
            }
            std::fs::read_to_string(abs).map_err(|e| e.to_string())
        },
    )
}

pub(crate) fn discover_from(
    files: &mut Vec<crate::verify::ProjectFile>,
    exists: impl Fn(&str) -> bool,
    load: impl Fn(&str) -> Result<String, String>,
) -> Result<(), String> {
    let mut seen: BTreeSet<_> = files.iter().map(|f| f.path.clone()).collect();
    let mut cursor = 0;
    while cursor < files.len() {
        let input = &files[cursor];
        let path = input.path.clone();
        let name = format!("/{path}");
        let parsed = parse_source_file(
            SourceFileParseOptions {
                file_name: name.clone(),
                path: Path::new(name),
                external_module_indicator_options: ExternalModuleIndicatorOptions::default(),
            },
            input.source.trim_start_matches('\u{FEFF}'),
            ScriptKind::TS,
        );
        for &stmt in parsed.statements.nodes() {
            let spec = match stmt.kind() {
                Kind::ImportDeclaration => Some(stmt.as_import_declaration().module_specifier),
                Kind::ExportDeclaration => stmt.as_export_declaration().module_specifier,
                _ => None,
            };
            let Some(spec) = spec else { continue };
            let text = module_specifier_text(spec, &path)?;
            let target = resolve_relative(&path, &text, |candidate| {
                std::path::Path::new(candidate)
                    .extension()
                    .is_some_and(|s| s.eq_ignore_ascii_case("ts"))
                    && exists(candidate)
            })?;
            if !seen.insert(target.clone()) {
                continue;
            }
            let source = load(&target)?;
            files.push(crate::verify::ProjectFile { path: target, source });
        }
        cursor += 1;
    }
    Ok(())
}

fn resolve_relative(
    importer: &str,
    specifier: &str,
    exists: impl Fn(&str) -> bool,
) -> Result<String, String> {
    if !(specifier.starts_with("./") || specifier.starts_with("../")) {
        return Err(format!(
            "unsupported module specifier {specifier:?} in {importer}; only relative module specifiers are supported"
        ));
    }
    let base_directory = importer.rsplit_once('/').map_or("", |(directory, _)| directory);
    let mut parts: Vec<&str> =
        if base_directory.is_empty() { Vec::new() } else { base_directory.split('/').collect() };
    for part in specifier.split('/') {
        match part {
            "" | "." => {}
            ".." => {
                if parts.pop().is_none() {
                    return Err(format!(
                        "module specifier {specifier:?} escapes the project root from {importer}"
                    ));
                }
            }
            part => parts.push(part),
        }
    }
    let base = parts.join("/");
    let mut candidates = Vec::new();
    let extension = base.rsplit_once('.').map(|(_, extension)| extension.to_ascii_lowercase());
    match extension.as_deref() {
        Some("ts") => candidates.push(base),
        Some("js") => {
            let stem = base.rsplit_once('.').map_or(base.as_str(), |(stem, _)| stem);
            candidates.push(format!("{stem}.ts"));
        }
        _ => {
            candidates.push(base.clone());
            candidates.push(format!("{base}.ts"));
            candidates.push(format!("{base}/index.ts"));
        }
    }
    for candidate in candidates {
        if exists(&candidate) {
            return Ok(candidate);
        }
    }
    Err(format!("cannot resolve module {specifier:?} imported from {importer}"))
}

fn parse_module_import(
    path: &str,
    statement: P<Node>,
    modules: &BTreeSet<String>,
    imports: &mut Vec<PendingImport>,
    namespace_imports: &mut Vec<(String, String)>,
) -> Result<(), String> {
    let declaration = statement.as_import_declaration();
    let specifier = module_specifier_text(declaration.module_specifier, path)?;
    let target_module = resolve_module_specifier(path, &specifier, modules)?;
    let Some(clause_node) = declaration.import_clause else {
        return Ok(());
    };
    if clause_node.is_type_only() {
        return Err(format!("type-only imports are not supported in {path}"));
    }
    let clause = clause_node.as_import_clause();
    if let Some(default_name) = clause.name() {
        if default_name.kind() != Kind::Identifier {
            return Err(format!("default import binding in {path} must be an identifier"));
        }
        imports.push(PendingImport {
            local_name: default_name.as_identifier().text().to_owned(),
            target_module: target_module.clone(),
            export_name: "default".to_owned(),
        });
    }
    if let Some(bindings) = clause.named_bindings {
        match bindings.kind() {
            Kind::NamedImports => {
                for element in bindings.as_named_imports().elements().nodes() {
                    let spec = element.as_import_specifier();
                    if spec.is_type_only() {
                        return Err(format!("type-only imports are not supported in {path}"));
                    }
                    let imported = spec.property_name().unwrap_or_else(|| spec.name());
                    let local = spec.name();
                    if imported.kind() != Kind::Identifier || local.kind() != Kind::Identifier {
                        return Err(format!("named import bindings in {path} must be identifiers"));
                    }
                    imports.push(PendingImport {
                        local_name: local.as_identifier().text().to_owned(),
                        target_module: target_module.clone(),
                        export_name: imported.as_identifier().text().to_owned(),
                    });
                }
            }
            Kind::NamespaceImport => {
                let name = bindings.as_namespace_import().name();
                if name.kind() != Kind::Identifier {
                    return Err(format!(
                        "namespace import binding in {path} must be an identifier"
                    ));
                }
                namespace_imports.push((name.as_identifier().text().to_owned(), target_module));
            }
            _ => {
                return Err(format!("unsupported import clause in {path}"));
            }
        }
    }
    Ok(())
}

fn parse_module_export(
    path: &str,
    statement: P<Node>,
    modules: &BTreeSet<String>,
    reexports: &mut Vec<(String, String, String)>,
    namespace_exports: &mut Vec<(String, String)>,
    local_exports: &mut Vec<(String, String)>,
    star_exports: &mut Vec<String>,
) -> Result<(), String> {
    let declaration = statement.as_export_declaration();
    if declaration.is_type_only() {
        return Err(format!("type-only exports are not supported in {path}"));
    }
    let Some(clause_node) = declaration.export_clause else {
        let Some(specifier_node) = declaration.module_specifier else {
            return Err(format!("unsupported export declaration in {path}"));
        };
        let specifier = module_specifier_text(specifier_node, path)?;
        star_exports.push(resolve_module_specifier(path, &specifier, modules)?);
        return Ok(());
    };
    if clause_node.kind() == Kind::NamespaceExport {
        let Some(specifier_node) = declaration.module_specifier else {
            return Err(format!("namespace export in {path} needs a module specifier"));
        };
        let specifier = module_specifier_text(specifier_node, path)?;
        let target_module = resolve_module_specifier(path, &specifier, modules)?;
        let name = clause_node.as_namespace_export().name();
        if name.kind() != Kind::Identifier {
            return Err(format!("namespace export name in {path} must be an identifier"));
        }
        namespace_exports.push((name.as_identifier().text().to_owned(), target_module));
        return Ok(());
    }
    if clause_node.kind() != Kind::NamedExports {
        return Err(format!("unsupported export declaration in {path}"));
    }
    let target_module = match declaration.module_specifier {
        Some(specifier_node) => {
            let specifier = module_specifier_text(specifier_node, path)?;
            Some(resolve_module_specifier(path, &specifier, modules)?)
        }
        None => None,
    };
    for element in clause_node.as_named_exports().elements().nodes() {
        let spec = element.as_export_specifier();
        if spec.is_type_only() {
            return Err(format!("type-only exports are not supported in {path}"));
        }
        let source = spec.property_name().unwrap_or_else(|| spec.name());
        let exported = spec.name();
        if source.kind() != Kind::Identifier || exported.kind() != Kind::Identifier {
            return Err(format!("export bindings in {path} must be identifiers"));
        }
        let source_name = source.as_identifier().text().to_owned();
        let export_name = exported.as_identifier().text().to_owned();
        if let Some(target_module) = &target_module {
            reexports.push((export_name, target_module.clone(), source_name));
        } else {
            local_exports.push((export_name, source_name));
        }
    }
    Ok(())
}

#[derive(Clone)]
enum ExportResolution {
    Function(String),
    Namespace(BTreeMap<String, String>),
}

fn resolve_namespace_members(
    module: &str,
    exports: &BTreeMap<String, BTreeMap<String, PendingExport>>,
    visiting: &mut BTreeSet<(String, String)>,
) -> Result<BTreeMap<String, String>, String> {
    let mut members = BTreeMap::new();
    if let Some(module_exports) = exports.get(module) {
        for export_name in module_exports.keys() {
            match resolve_module_export_tag(module, export_name, exports, visiting)? {
                ExportResolution::Function(canonical) => {
                    members.insert(export_name.clone(), canonical);
                }
                ExportResolution::Namespace(_) => {
                    return Err(format!(
                        "nested namespace export {module}:{export_name} is not supported"
                    ));
                }
            }
        }
    }
    Ok(members)
}

fn resolve_module_export_tag(
    module: &str,
    export_name: &str,
    exports: &BTreeMap<String, BTreeMap<String, PendingExport>>,
    visiting: &mut BTreeSet<(String, String)>,
) -> Result<ExportResolution, String> {
    let key = (module.to_owned(), export_name.to_owned());
    if !visiting.insert(key.clone()) {
        return Err(format!("cyclic re-export while resolving {module}:{export_name}"));
    }
    let result = match exports.get(module).and_then(|module| module.get(export_name)) {
        Some(PendingExport::Function(canonical)) => {
            Ok(ExportResolution::Function(canonical.clone()))
        }
        Some(PendingExport::Reexport { module, export_name }) => {
            resolve_module_export_tag(module, export_name, exports, visiting)
        }
        Some(PendingExport::Namespace(target)) => {
            Ok(ExportResolution::Namespace(resolve_namespace_members(target, exports, visiting)?))
        }
        None => Err(format!("module {module} has no exported function {export_name}")),
    };
    visiting.remove(&key);
    result
}

fn resolve_module_export(
    module: &str,
    export_name: &str,
    exports: &BTreeMap<String, BTreeMap<String, PendingExport>>,
    visiting: &mut BTreeSet<(String, String)>,
) -> Result<String, String> {
    match resolve_module_export_tag(module, export_name, exports, visiting)? {
        ExportResolution::Function(canonical) => Ok(canonical),
        ExportResolution::Namespace(_) => {
            Err(format!("export {module}:{export_name} is a namespace object, not a function"))
        }
    }
}

/// Lower a checked multi-file project with relative named imports and exports.
pub fn lower_module_source_files(
    files: &BTreeMap<String, P<SourceFile>>,
    entry: &str,
) -> Result<Program, String> {
    lower_module_project(files, entry).map(|(program, _)| program)
}

pub fn lower_module_project(
    files: &BTreeMap<String, P<SourceFile>>,
    entry: &str,
) -> Result<(Program, BTreeMap<String, String>), String> {
    if !files.contains_key(entry) {
        return Err(format!("project entry {entry:?} is not one of the project files"));
    }
    let modules: BTreeSet<String> = files.keys().cloned().collect();
    let mut all_identifiers = BTreeSet::new();
    for file in files.values() {
        all_identifiers.extend(collect_identifiers(*file));
    }
    let mut function_names = NameAllocator::new(BTreeSet::new());
    let mut analyses = Vec::new();
    for (path, file) in files {
        let mut functions = Vec::new();
        let mut function_sources = BTreeSet::new();
        let file_hash = source_hash(file.text());
        let mut imports = Vec::new();
        let mut namespace_imports = Vec::new();
        let mut direct_exports = Vec::new();
        let mut reexports = Vec::new();
        let mut namespace_exports = Vec::new();
        let mut local_exports = Vec::new();
        let mut star_exports = Vec::new();
        for statement in file.statements.nodes() {
            if is_data_declaration(*statement)? || is_literal_generator(*statement, *file)? {
                continue;
            }
            match statement.kind() {
                Kind::FunctionDeclaration => {
                    let mut header = header_impl(*statement, *file, &file_hash, false, true)?;
                    let source_name = header.name.clone();
                    if !function_sources.insert(source_name.clone()) {
                        return Err(format!("duplicate function {source_name} in {path}"));
                    }
                    let canonical = function_names.fresh(&source_name);
                    header.name.clone_from(&canonical);
                    header.module_path = Some(path.clone());
                    header.source_name = Some(source_name.clone());
                    if header.default {
                        direct_exports.push(("default".to_owned(), canonical));
                    } else if header.exported {
                        direct_exports.push((source_name.clone(), canonical));
                    }
                    functions.push(ModuleFunctionDecl {
                        source_name,
                        function: header,
                        node: *statement,
                    });
                }
                Kind::ImportDeclaration => {
                    parse_module_import(
                        path,
                        *statement,
                        &modules,
                        &mut imports,
                        &mut namespace_imports,
                    )?;
                }
                Kind::ExportDeclaration => {
                    parse_module_export(
                        path,
                        *statement,
                        &modules,
                        &mut reexports,
                        &mut namespace_exports,
                        &mut local_exports,
                        &mut star_exports,
                    )?;
                }
                Kind::EmptyStatement | Kind::InterfaceDeclaration => {}
                _ => {
                    return Err(format!(
                        "unsupported top-level statement {:?} in {path}; only functions, imports and exports are supported",
                        statement.kind()
                    ));
                }
            }
        }
        analyses.push(ModuleAnalysis {
            path: path.clone(),
            file: *file,
            functions,
            imports,
            namespace_imports,
            direct_exports,
            reexports,
            namespace_exports,
            local_exports,
            star_exports,
        });
    }
    let mut exports: BTreeMap<String, BTreeMap<String, PendingExport>> = BTreeMap::new();
    for analysis in &analyses {
        let module_exports = exports.entry(analysis.path.clone()).or_default();
        for (export_name, canonical) in &analysis.direct_exports {
            if module_exports
                .insert(export_name.clone(), PendingExport::Function(canonical.clone()))
                .is_some()
            {
                return Err(format!("duplicate export {export_name} in {}", analysis.path));
            }
        }
        for (export_name, target_module, source_export) in &analysis.reexports {
            if module_exports
                .insert(
                    export_name.clone(),
                    PendingExport::Reexport {
                        module: target_module.clone(),
                        export_name: source_export.clone(),
                    },
                )
                .is_some()
            {
                return Err(format!("duplicate export {export_name} in {}", analysis.path));
            }
        }
        for (export_name, target_module) in &analysis.namespace_exports {
            if module_exports
                .insert(export_name.clone(), PendingExport::Namespace(target_module.clone()))
                .is_some()
            {
                return Err(format!("duplicate export {export_name} in {}", analysis.path));
            }
        }
    }
    for analysis in &analyses {
        let local_functions: BTreeMap<String, String> = analysis
            .functions
            .iter()
            .map(|function| (function.source_name.clone(), function.function.name.clone()))
            .collect();
        let mut bindings = BTreeMap::new();
        let mut namespace_names = BTreeSet::new();
        for (local_name, _) in &analysis.namespace_imports {
            if local_functions.contains_key(local_name)
                || analysis.imports.iter().any(|import| import.local_name == *local_name)
                || !namespace_names.insert(local_name.clone())
            {
                return Err(format!("duplicate local binding {local_name} in {}", analysis.path));
            }
        }
        for import in &analysis.imports {
            if local_functions.contains_key(&import.local_name)
                || bindings
                    .insert(
                        import.local_name.clone(),
                        (import.target_module.clone(), import.export_name.clone()),
                    )
                    .is_some()
            {
                return Err(format!(
                    "duplicate local binding {} in {}",
                    import.local_name, analysis.path
                ));
            }
        }
        let module_exports = exports.entry(analysis.path.clone()).or_default();
        for (export_name, local_name) in &analysis.local_exports {
            let pending = if let Some(canonical) = local_functions.get(local_name) {
                PendingExport::Function(canonical.clone())
            } else if let Some((target_module, target_export)) = bindings.get(local_name) {
                PendingExport::Reexport {
                    module: target_module.clone(),
                    export_name: target_export.clone(),
                }
            } else {
                return Err(format!(
                    "export {local_name} in {} does not name a local function or import",
                    analysis.path
                ));
            };
            if module_exports.insert(export_name.clone(), pending).is_some() {
                return Err(format!("duplicate export {export_name} in {}", analysis.path));
            }
        }
    }
    loop {
        let mut changed = false;
        for analysis in &analyses {
            let mut target_exports = Vec::new();
            for target in &analysis.star_exports {
                if let Some(module_exports) = exports.get(target) {
                    target_exports.extend(
                        module_exports
                            .keys()
                            .filter(|name| name.as_str() != "default")
                            .cloned()
                            .map(|name| (target.clone(), name)),
                    );
                }
            }
            let module_exports = exports.entry(analysis.path.clone()).or_default();
            for (target, export_name) in target_exports {
                if !module_exports.contains_key(&export_name) {
                    module_exports.insert(
                        export_name.clone(),
                        PendingExport::Reexport { module: target, export_name },
                    );
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    for analysis in &analyses {
        for (export_name, _, _) in &analysis.reexports {
            resolve_module_export(&analysis.path, export_name, &exports, &mut BTreeSet::new())?;
        }
    }
    let mut entry_exports = BTreeMap::new();
    if let Some(module_exports) = exports.get(entry) {
        let export_names: Vec<String> = module_exports.keys().cloned().collect();
        for export_name in export_names {
            let canonical =
                resolve_module_export(entry, &export_name, &exports, &mut BTreeSet::new())?;
            entry_exports.insert(export_name, canonical);
        }
    }
    let mut call_aliases_by_module: BTreeMap<String, BTreeMap<String, String>> = BTreeMap::new();
    let mut namespaces_by_module: BTreeMap<String, BTreeMap<String, BTreeMap<String, String>>> =
        BTreeMap::new();
    let mut signatures = BTreeMap::new();
    let mut canonical_names = BTreeSet::new();
    for analysis in &analyses {
        let mut aliases = BTreeMap::new();
        let mut module_namespaces = BTreeMap::new();
        for function in &analysis.functions {
            aliases.insert(function.source_name.clone(), function.function.name.clone());
            canonical_names.insert(function.function.name.clone());
            signatures.insert(
                function.function.name.clone(),
                Signature {
                    has_exception_contract: function.function.no_throw
                        || !function.function.signals.is_empty(),
                    is_async: function.function.is_async,
                    return_type: function.function.return_type,
                },
            );
        }
        for import in &analysis.imports {
            match resolve_module_export_tag(
                &import.target_module,
                &import.export_name,
                &exports,
                &mut BTreeSet::new(),
            )? {
                ExportResolution::Function(canonical) => {
                    aliases.insert(import.local_name.clone(), canonical);
                }
                ExportResolution::Namespace(members) => {
                    module_namespaces.insert(import.local_name.clone(), members);
                }
            }
        }
        call_aliases_by_module.insert(analysis.path.clone(), aliases);
        for (local_name, target_module) in &analysis.namespace_imports {
            let mut members = BTreeMap::new();
            if let Some(module_exports) = exports.get(target_module) {
                for export_name in module_exports.keys() {
                    let canonical = resolve_module_export(
                        target_module,
                        export_name,
                        &exports,
                        &mut BTreeSet::new(),
                    )?;
                    members.insert(export_name.clone(), canonical);
                }
            }
            module_namespaces.insert(local_name.clone(), members);
        }
        namespaces_by_module.insert(analysis.path.clone(), module_namespaces);
    }
    for analysis in &analyses {
        let aliases = &call_aliases_by_module[&analysis.path];
        for statement in analysis.file.statements.nodes() {
            validate_await(
                *statement,
                &signatures,
                aliases,
                &namespaces_by_module[&analysis.path],
                is_async_function(*statement),
                false,
            )?;
        }
    }
    let mut used_identifiers = all_identifiers;
    used_identifiers.extend(canonical_names);
    // Collection callbacks need the resolved declaration (including the
    // defining file for annotations), not just the imported spelling.
    let sources: BTreeMap<_, _> = analyses
        .iter()
        .flat_map(|m| m.functions.iter().map(move |d| (d.function.name.clone(), (m.file, d.node))))
        .collect();
    let mut functions = Vec::new();
    for analysis in analyses {
        let aliases = &call_aliases_by_module[&analysis.path];
        let namespaces = &namespaces_by_module[&analysis.path];
        let callbacks: collections::Sources = aliases
            .iter()
            .filter_map(|(name, canonical)| {
                let &(file, node) = sources.get(canonical)?;
                (file != analysis.file).then(|| (name.clone(), (file, node)))
            })
            .collect();
        for mut declaration in analysis.functions {
            let anns = annotations_for_node(analysis.file, declaration.node);
            if anns.iter().any(|a| a.kind == AnnotationKind::Collections) {
                declaration.function.collection_query =
                    Some(collections::lower(declaration.node, analysis.file, &anns, &callbacks)?);
            }
            let Some(body) = declaration.node.as_function_declaration().body() else {
                return Err(format!("function {} has no body", declaration.function.name));
            };
            let mut types = Types::new(
                &signatures,
                aliases,
                namespaces,
                &declaration.function.params,
                analysis.file,
                used_identifiers.clone(),
            );
            types.arithmetic = declaration.function.arithmetic;
            declaration.function.body =
                proof_body(declaration.node, body, &mut types, &declaration.function)?;
            crate::vc::validate_contracts(&declaration.function)?;
            validate_restricted_calls(&declaration.function.body, &signatures, false)?;
            functions.push(declaration.function);
        }
    }
    let program = Program { functions };
    crate::vc::validate_recursive_decreases(&program)?;
    Ok((program, entry_exports))
}

// Check the source tree before lowering erases unary plus, unrolls empty
// loops, or discards other syntax. This also covers trusted and unchecked code.
fn validate_await(
    node: P<Node>,
    functions: &BTreeMap<String, Signature>,
    call_aliases: &BTreeMap<String, String>,
    namespaces: &BTreeMap<String, BTreeMap<String, String>>,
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
            return validate_await(operand, functions, call_aliases, namespaces, true, true);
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
                let resolved = call_aliases.get(name).map_or(name, String::as_str);
                if functions.get(resolved).is_some_and(|signature| signature.is_async) {
                    return Err(format!("call to async function {name} must be awaited"));
                }
            } else if callee.kind() == Kind::PropertyAccessExpression {
                let access = callee.as_property_access_expression();
                if access.expression().kind() == Kind::Identifier
                    && access.name().kind() == Kind::Identifier
                {
                    let object = access.expression().as_identifier().text();
                    let member = access.name().as_identifier().text();
                    let resolved = namespaces
                        .get(object)
                        .and_then(|members| members.get(member))
                        .cloned()
                        .unwrap_or_else(|| format!("{object}.{member}"));
                    if functions.get(&resolved).is_some_and(|signature| signature.is_async) {
                        return Err(format!(
                            "call to async function {object}.{member} must be awaited"
                        ));
                    }
                }
            }
        }
        _ => {}
    }
    let mut result = Ok(());
    node.for_each_child(&mut |child| {
        result = validate_await(child, functions, call_aliases, namespaces, is_async, false);
        result.is_err()
    });
    result
}

fn validate_user_identifier(name: &str) -> Result<(), String> {
    if matches!(name, "Error" | "Math" | "this") {
        return Err(format!("identifier {name} is reserved"));
    }
    Ok(())
}

pub(super) fn collect_identifiers(file: P<SourceFile>) -> BTreeSet<String> {
    fn visit(node: P<Node>, identifiers: &mut BTreeSet<String>) {
        if node.kind() == Kind::Identifier {
            identifiers.insert(node.as_identifier().text().to_owned());
        }
        node.for_each_child(&mut |child| {
            visit(child, identifiers);
            false
        });
    }
    let mut identifiers = BTreeSet::new();
    for statement in file.statements.nodes() {
        visit(*statement, &mut identifiers);
    }
    identifiers
}

fn normalize_boolean_equalities<F>(formula: BoolExpr, resolve: &F) -> BoolExpr
where
    F: Fn(&str) -> Option<Type>,
{
    match formula {
        BoolExpr::Compare(op @ (CmpOp::Eq | CmpOp::Ne), left, right) => {
            if let (NumExpr::Var(left_name), NumExpr::Var(right_name)) = (&*left, &*right)
                && resolve(left_name) == Some(Type::String)
                && resolve(right_name) == Some(Type::String)
            {
                let eq = BoolExpr::StringEq {
                    left: StringExpr::Var(left_name.clone()),
                    right: StringExpr::Var(right_name.clone()),
                };
                return if op == CmpOp::Eq { eq } else { BoolExpr::not(eq) };
            }
            if let (NumExpr::Var(left_name), NumExpr::Var(right_name)) = (&*left, &*right)
                && resolve(left_name) == Some(Type::Boolean)
                && resolve(right_name) == Some(Type::Boolean)
            {
                let equality = BoolExpr::iff(
                    BoolExpr::Var(left_name.clone()),
                    BoolExpr::Var(right_name.clone()),
                );
                return if op == CmpOp::Eq { equality } else { BoolExpr::not(equality) };
            }
            BoolExpr::Compare(op, left, right)
        }
        BoolExpr::Await(value) => {
            BoolExpr::Await(Box::new(normalize_boolean_equalities(*value, resolve)))
        }
        BoolExpr::Not(value) => {
            BoolExpr::Not(Box::new(normalize_boolean_equalities(*value, resolve)))
        }
        BoolExpr::And(left, right) => BoolExpr::And(
            Box::new(normalize_boolean_equalities(*left, resolve)),
            Box::new(normalize_boolean_equalities(*right, resolve)),
        ),
        BoolExpr::Or(left, right) => BoolExpr::Or(
            Box::new(normalize_boolean_equalities(*left, resolve)),
            Box::new(normalize_boolean_equalities(*right, resolve)),
        ),
        BoolExpr::Implies(left, right) => BoolExpr::Implies(
            Box::new(normalize_boolean_equalities(*left, resolve)),
            Box::new(normalize_boolean_equalities(*right, resolve)),
        ),
        BoolExpr::Iff(left, right) => BoolExpr::Iff(
            Box::new(normalize_boolean_equalities(*left, resolve)),
            Box::new(normalize_boolean_equalities(*right, resolve)),
        ),
        other => other,
    }
}

struct DivisionSpans<'a> {
    file: P<SourceFile>,
    text: &'a str,
    start: u32,
    next: usize,
    fallback: SourceSpan,
}

impl DivisionSpans<'_> {
    fn next_span(&mut self) -> SourceSpan {
        let Some(offset) = self.text[self.next..].find('/') else {
            return self.fallback;
        };
        let absolute = self.start + (self.next + offset) as u32;
        self.next += offset + 1;
        offset_span(self.file, absolute, absolute + 1)
    }
}

fn attach_bool_formula(
    expression: BoolExpr,
    file: P<SourceFile>,
    annotation: &Annotation,
) -> BoolExpr {
    let mut spans = DivisionSpans {
        file,
        text: &annotation.text,
        start: annotation.text_start,
        next: 0,
        fallback: annotation.span,
    };
    attach_bool_span(expression, &mut spans)
}

fn attach_num_formula(
    expression: NumExpr,
    file: P<SourceFile>,
    annotation: &Annotation,
) -> NumExpr {
    let mut spans = DivisionSpans {
        file,
        text: &annotation.text,
        start: annotation.text_start,
        next: 0,
        fallback: annotation.span,
    };
    attach_num_span(expression, &mut spans)
}

fn attach_bool_span(expression: BoolExpr, spans: &mut DivisionSpans<'_>) -> BoolExpr {
    match expression {
        BoolExpr::Await(value) => BoolExpr::Await(Box::new(attach_bool_span(*value, spans))),
        BoolExpr::True | BoolExpr::False | BoolExpr::Var(_) => expression,
        BoolExpr::Not(value) => BoolExpr::Not(Box::new(attach_bool_span(*value, spans))),
        BoolExpr::And(left, right) => BoolExpr::And(
            Box::new(attach_bool_span(*left, spans)),
            Box::new(attach_bool_span(*right, spans)),
        ),
        BoolExpr::Or(left, right) => BoolExpr::Or(
            Box::new(attach_bool_span(*left, spans)),
            Box::new(attach_bool_span(*right, spans)),
        ),
        BoolExpr::Implies(left, right) => BoolExpr::Implies(
            Box::new(attach_bool_span(*left, spans)),
            Box::new(attach_bool_span(*right, spans)),
        ),
        BoolExpr::Iff(left, right) => BoolExpr::Iff(
            Box::new(attach_bool_span(*left, spans)),
            Box::new(attach_bool_span(*right, spans)),
        ),
        BoolExpr::Compare(op, left, right) => BoolExpr::Compare(
            op,
            Box::new(attach_num_span(*left, spans)),
            Box::new(attach_num_span(*right, spans)),
        ),
        BoolExpr::StringEq { left, right } => BoolExpr::StringEq {
            left: attach_string_span(left, spans),
            right: attach_string_span(right, spans),
        },
        BoolExpr::StringMethod { object, method, args } => BoolExpr::StringMethod {
            object: Box::new(attach_string_span(*object, spans)),
            method,
            args: args.into_iter().map(|arg| attach_expr_span(arg, spans)).collect(),
        },
        BoolExpr::Call { name, args, span: call_span } => BoolExpr::Call {
            name,
            args: args.into_iter().map(|arg| attach_expr_span(arg, spans)).collect(),
            span: if call_span == SourceSpan::default() { spans.fallback } else { call_span },
        },
        BoolExpr::ArrayIndex { name, index } => BoolExpr::ArrayIndex { name, index },
        BoolExpr::DynamicIndex { name, index, span } => {
            BoolExpr::DynamicIndex { name, index: Box::new(attach_num_span(*index, spans)), span }
        }
        BoolExpr::Ite { cond, then_value, else_value } => BoolExpr::Ite {
            cond: Box::new(attach_bool_span(*cond, spans)),
            then_value: Box::new(attach_bool_span(*then_value, spans)),
            else_value: Box::new(attach_bool_span(*else_value, spans)),
        },
    }
}

fn attach_num_span(expression: NumExpr, spans: &mut DivisionSpans<'_>) -> NumExpr {
    match expression {
        NumExpr::Await(value) => NumExpr::Await(Box::new(attach_num_span(*value, spans))),
        NumExpr::Decimal(_) | NumExpr::Const(_) | NumExpr::Var(_) => expression,
        NumExpr::Add(left, right) => {
            NumExpr::add(attach_num_span(*left, spans), attach_num_span(*right, spans))
        }
        NumExpr::Sub(left, right) => {
            NumExpr::sub(attach_num_span(*left, spans), attach_num_span(*right, spans))
        }
        NumExpr::Mul(left, right) => {
            NumExpr::mul(attach_num_span(*left, spans), attach_num_span(*right, spans))
        }
        NumExpr::Div { left, right, .. } => {
            let left = attach_num_span(*left, spans);
            let span = spans.next_span();
            let right = attach_num_span(*right, spans);
            NumExpr::div_at(left, right, span)
        }
        NumExpr::Neg(value) => NumExpr::neg(attach_num_span(*value, spans)),
        NumExpr::Ite { cond, then_value, else_value } => NumExpr::Ite {
            cond: Box::new(attach_bool_span(*cond, spans)),
            then_value: Box::new(attach_num_span(*then_value, spans)),
            else_value: Box::new(attach_num_span(*else_value, spans)),
        },
        NumExpr::Call { name, args, span: call_span } => NumExpr::Call {
            name,
            args: args.into_iter().map(|arg| attach_expr_span(arg, spans)).collect(),
            span: if call_span == SourceSpan::default() { spans.fallback } else { call_span },
        },
        NumExpr::Index { name, index } => NumExpr::Index { name, index },
        NumExpr::DynamicIndex { name, index, span } => {
            NumExpr::DynamicIndex { name, index: Box::new(attach_num_span(*index, spans)), span }
        }
        NumExpr::Length { name } => NumExpr::Length { name },
        NumExpr::StringLength(value) => {
            NumExpr::StringLength(Box::new(attach_string_span(*value, spans)))
        }
        NumExpr::StringMethod { object, method, args } => NumExpr::StringMethod {
            object: Box::new(attach_string_span(*object, spans)),
            method,
            args: args.into_iter().map(|arg| attach_expr_span(arg, spans)).collect(),
        },
    }
}

fn attach_expr_span(expression: Expr, spans: &mut DivisionSpans<'_>) -> Expr {
    match expression {
        Expr::Await(value) => Expr::Await(Box::new(attach_expr_span(*value, spans))),
        Expr::Var(_) | Expr::Error(_) | Expr::String(_) | Expr::Field { .. } => expression,
        Expr::Num(value) => Expr::Num(attach_num_span(value, spans)),
        Expr::Bool(value) => Expr::Bool(attach_bool_span(value, spans)),
        Expr::Call { name, args, span: call_span } => Expr::Call {
            name,
            args: args.into_iter().map(|arg| attach_expr_span(arg, spans)).collect(),
            span: if call_span == SourceSpan::default() { spans.fallback } else { call_span },
        },
        Expr::Array(elements) => Expr::Array(
            elements.into_iter().map(|element| attach_expr_span(element, spans)).collect(),
        ),
        Expr::BoolArray(elements) => Expr::BoolArray(
            elements.into_iter().map(|element| attach_expr_span(element, spans)).collect(),
        ),
        Expr::StringArray(elements) => Expr::StringArray(
            elements.into_iter().map(|element| attach_string_span(element, spans)).collect(),
        ),
        Expr::StringConcat { left, right } => Expr::StringConcat {
            left: attach_string_span(left, spans),
            right: attach_string_span(right, spans),
        },
        Expr::StringSplit { object, separator, limit } => Expr::StringSplit {
            object: Box::new(attach_string_span(*object, spans)),
            separator: attach_string_span(separator, spans),
            limit: limit.map(|limit| attach_num_span(limit, spans)),
        },
        Expr::StringArrayIndex { array, index } => {
            Expr::StringArrayIndex { array: Box::new(attach_expr_span(*array, spans)), index }
        }
        Expr::Index { name, index } => Expr::Index { name, index },
        Expr::StringValue(value) => Expr::StringValue(Box::new(attach_string_span(*value, spans))),
        Expr::DynamicError(value) => {
            Expr::DynamicError(Box::new(attach_string_span(*value, spans)))
        }
        Expr::Record(fields) => Expr::Record(
            fields
                .into_iter()
                .map(|(field, value)| (field, attach_expr_span(value, spans)))
                .collect(),
        ),
    }
}

fn attach_string_span(expression: StringExpr, spans: &mut DivisionSpans<'_>) -> StringExpr {
    match expression {
        StringExpr::Await(value) => StringExpr::Await(Box::new(attach_string_span(*value, spans))),
        StringExpr::Const(_) | StringExpr::Var(_) => expression,
        StringExpr::Concat(left, right) => StringExpr::Concat(
            Box::new(attach_string_span(*left, spans)),
            Box::new(attach_string_span(*right, spans)),
        ),
        StringExpr::Index { name, index } => StringExpr::Index { name, index },
        StringExpr::ArrayIndex { array, index } => {
            StringExpr::ArrayIndex { array: Box::new(attach_string_span(*array, spans)), index }
        }
        StringExpr::Method { object, method, args } => StringExpr::Method {
            object: Box::new(attach_string_span(*object, spans)),
            method,
            args: args.into_iter().map(|arg| attach_expr_span(arg, spans)).collect(),
        },
    }
}

fn offset_span(file: P<SourceFile>, start: u32, end: u32) -> SourceSpan {
    let (line, character) =
        tsrs_scanner::get_ecma_line_and_utf16_character_of_position(&*file, start);
    SourceSpan { start, end, line: line as u32 + 1, column: character + 1 }
}

fn ensure_num_initialized(expression: &NumExpr, types: &Types<'_>) -> Result<(), String> {
    match expression {
        NumExpr::Await(value) | NumExpr::Neg(value) => ensure_num_initialized(value, types),
        NumExpr::DynamicIndex { name, index, .. } => {
            types.ensure_initialized(&name.value)?;
            ensure_num_initialized(index, types)
        }
        NumExpr::Decimal(_) | NumExpr::Const(_) => Ok(()),
        NumExpr::Var(name) => {
            if name != "result" && !name.starts_with("old(") {
                types.ensure_initialized(name)?;
            }
            Ok(())
        }
        NumExpr::Add(left, right)
        | NumExpr::Sub(left, right)
        | NumExpr::Mul(left, right)
        | NumExpr::Div { left, right, .. } => {
            ensure_num_initialized(left, types)?;
            ensure_num_initialized(right, types)
        }
        NumExpr::Call { args, .. } | NumExpr::StringMethod { args, .. } => {
            for argument in args {
                ensure_expr_initialized(argument, types)?;
            }
            Ok(())
        }
        NumExpr::Index { name, .. } | NumExpr::Length { name } => {
            types.ensure_initialized(&name.value)
        }
        NumExpr::StringLength(value) => ensure_string_initialized(value, types),
        NumExpr::Ite { cond, then_value, else_value } => {
            ensure_bool_initialized(cond, types)?;
            ensure_num_initialized(then_value, types)?;
            ensure_num_initialized(else_value, types)
        }
    }
}

fn ensure_bool_initialized(expression: &BoolExpr, types: &Types<'_>) -> Result<(), String> {
    match expression {
        BoolExpr::Await(value) | BoolExpr::Not(value) => ensure_bool_initialized(value, types),
        BoolExpr::DynamicIndex { name, index, .. } => {
            types.ensure_initialized(&name.value)?;
            ensure_num_initialized(index, types)
        }
        BoolExpr::True | BoolExpr::False => Ok(()),
        BoolExpr::Var(name) => {
            if name != "result" && !name.starts_with("old(") {
                types.ensure_initialized(name)?;
            }
            Ok(())
        }
        BoolExpr::And(left, right)
        | BoolExpr::Or(left, right)
        | BoolExpr::Implies(left, right)
        | BoolExpr::Iff(left, right) => {
            ensure_bool_initialized(left, types)?;
            ensure_bool_initialized(right, types)
        }
        BoolExpr::Compare(_, left, right) => {
            ensure_num_initialized(left, types)?;
            ensure_num_initialized(right, types)
        }
        BoolExpr::StringEq { left, right } => {
            ensure_string_initialized(left, types)?;
            ensure_string_initialized(right, types)
        }
        BoolExpr::StringMethod { object, args, .. } => {
            ensure_string_initialized(object, types)?;
            for argument in args {
                ensure_expr_initialized(argument, types)?;
            }
            Ok(())
        }
        BoolExpr::Call { args, .. } => {
            for argument in args {
                ensure_expr_initialized(argument, types)?;
            }
            Ok(())
        }
        BoolExpr::Ite { cond, then_value, else_value } => {
            ensure_bool_initialized(cond, types)?;
            ensure_bool_initialized(then_value, types)?;
            ensure_bool_initialized(else_value, types)
        }
        BoolExpr::ArrayIndex { name, .. } => types.ensure_initialized(&name.value),
    }
}

fn ensure_expr_initialized(expression: &Expr, types: &Types<'_>) -> Result<(), String> {
    match expression {
        Expr::Await(value) => ensure_expr_initialized(value, types),
        Expr::Var(name) | Expr::Field { name, .. } => types.ensure_initialized(name),
        Expr::Error(_) | Expr::String(_) => Ok(()),
        Expr::Num(value) => ensure_num_initialized(value, types),
        Expr::Bool(value) => ensure_bool_initialized(value, types),
        Expr::Call { args, .. } => {
            for argument in args {
                ensure_expr_initialized(argument, types)?;
            }
            Ok(())
        }
        Expr::Array(elements) | Expr::BoolArray(elements) => {
            for element in elements {
                ensure_expr_initialized(element, types)?;
            }
            Ok(())
        }
        Expr::Record(fields) => {
            for (_, value) in fields {
                ensure_expr_initialized(value, types)?;
            }
            Ok(())
        }
        Expr::StringArray(elements) => {
            for element in elements {
                ensure_string_initialized(element, types)?;
            }
            Ok(())
        }
        Expr::StringConcat { left, right } => {
            ensure_string_initialized(left, types)?;
            ensure_string_initialized(right, types)
        }
        Expr::StringSplit { object, separator, limit } => {
            ensure_string_initialized(object, types)?;
            ensure_string_initialized(separator, types)?;
            if let Some(limit) = limit {
                ensure_num_initialized(limit, types)?;
            }
            Ok(())
        }
        Expr::StringArrayIndex { array, .. } => ensure_expr_initialized(array, types),
        Expr::Index { name, .. } => types.ensure_initialized(&name.value),
        Expr::StringValue(value) | Expr::DynamicError(value) => {
            ensure_string_initialized(value, types)
        }
    }
}

fn ensure_string_initialized(expression: &StringExpr, types: &Types<'_>) -> Result<(), String> {
    match expression {
        StringExpr::Await(value) => ensure_string_initialized(value, types),
        StringExpr::Const(_) => Ok(()),
        StringExpr::Var(name) => types.ensure_initialized(name),
        StringExpr::Concat(left, right) => {
            ensure_string_initialized(left, types)?;
            ensure_string_initialized(right, types)
        }
        StringExpr::Index { name, .. } => types.ensure_initialized(&name.value),
        StringExpr::ArrayIndex { array, .. } => ensure_string_initialized(array, types),
        StringExpr::Method { object, args, .. } => {
            ensure_string_initialized(object, types)?;
            for argument in args {
                ensure_expr_initialized(argument, types)?;
            }
            Ok(())
        }
    }
}

pub(super) fn lower_header(
    node: P<Node>,
    file: P<SourceFile>,
    file_hash: &str,
    runtime: bool,
) -> Result<Function, String> {
    header_impl(node, file, file_hash, runtime, false)
}
fn header_impl(
    node: P<Node>,
    file: P<SourceFile>,
    file_hash: &str,
    runtime: bool,
    defer_collections: bool,
) -> Result<Function, String> {
    let source = file.text();
    let declaration = node.as_function_declaration();
    if declaration.asterisk_token().is_some() {
        return Err("generators are not supported".to_owned());
    }
    let is_async = is_async_function(node);
    let modifiers = node.modifier_flags();
    let exported = modifiers.contains(ModifierFlags::Export);
    let is_default = modifiers.contains(ModifierFlags::Default);
    if is_default && !exported {
        return Err("default export requires export".to_owned());
    }
    let name = declaration
        .name()
        .map(|name| name.as_identifier().text().to_owned())
        .ok_or_else(|| "anonymous functions are not supported".to_owned())?;
    validate_user_identifier(&name)?;
    let offset = tsrs_scanner::get_token_pos_of_node(node, file, false);
    let line = line_number_at(source, offset);
    let anns = annotations_for_node(file, node);
    let symbolic = anns.iter().any(|a| a.kind == AnnotationKind::Collections);
    let predicates = crate::contracts::Predicates::from_annotations(&anns)?;
    let mut requires = Vec::new();
    let mut ensures = Vec::new();
    let mut requires_spans = Vec::new();
    let mut ensures_spans = Vec::new();
    let mut heap = false;
    let mut arithmetic = crate::ir::Arithmetic::Kernel;
    let mut trusted = false;
    let mut verified = false;
    let mut total = false;
    let mut never_panics = false;
    let mut no_throw = false;
    let mut signals = Vec::new();
    let mut decreases = None;
    let mut decreases_span = None;
    for annotation in &anns {
        if symbolic {
            match annotation.kind {
                AnnotationKind::Collections | AnnotationKind::Verified => {
                    arithmetic = crate::ir::Arithmetic::Collections;
                    verified = true;
                }
                AnnotationKind::Total => total = true,
                AnnotationKind::Schedule
                | AnnotationKind::Pure
                | AnnotationKind::Reads
                | AnnotationKind::Modifies
                | AnnotationKind::Preserves
                | AnnotationKind::Requires
                | AnnotationKind::Ensures
                | AnnotationKind::Decreases
                | AnnotationKind::Signals => {}
                _ => return Err("unsupported annotation with @collections".to_owned()),
            }
            continue;
        }
        match annotation.kind {
            AnnotationKind::Schedule
            | AnnotationKind::Pure
            | AnnotationKind::Reads
            | AnnotationKind::Modifies
            | AnnotationKind::Preserves => {
                return Err("effect contracts require @collections".into());
            }
            AnnotationKind::Collections => unreachable!(),
            AnnotationKind::Requires => {
                requires.push(attach_bool_formula(
                    crate::contracts::parse_condition(&annotation.text, false, &predicates)?,
                    file,
                    annotation,
                ));
                requires_spans.push(annotation.span);
            }
            AnnotationKind::Ensures => {
                ensures.push(attach_bool_formula(
                    crate::contracts::parse_condition(&annotation.text, false, &predicates)?,
                    file,
                    annotation,
                ));
                ensures_spans.push(annotation.span);
            }
            AnnotationKind::Ghost => return Err("@ghost belongs before a statement".to_owned()),
            AnnotationKind::Heap => {
                heap = true;
                verified = true;
            }
            AnnotationKind::Nonlinear | AnnotationKind::Ieee754 => {
                if arithmetic != crate::ir::Arithmetic::Kernel {
                    return Err("duplicate arithmetic mode".to_owned());
                }
                arithmetic = if annotation.kind == AnnotationKind::Ieee754 {
                    crate::ir::Arithmetic::Ieee754
                } else {
                    crate::ir::Arithmetic::Nonlinear
                };
                verified = true;
            }
            AnnotationKind::Trusted => trusted = true,
            AnnotationKind::Verified | AnnotationKind::Finite => verified = true,
            AnnotationKind::Total => total = true,
            AnnotationKind::NeverPanics => never_panics = true,
            AnnotationKind::Signals => signals.push((
                attach_bool_formula(
                    crate::contracts::parse_condition(&annotation.text, false, &predicates)?,
                    file,
                    annotation,
                ),
                annotation.span,
            )),
            AnnotationKind::NoThrow => no_throw = true,
            AnnotationKind::Decreases => {
                if decreases.is_some() {
                    return Err(format!("multiple @decreases annotations on {name}"));
                }
                decreases =
                    Some(attach_num_formula(parse_num(&annotation.text)?, file, annotation));
                decreases_span = Some(annotation.span);
            }
            AnnotationKind::Predicate
            | AnnotationKind::Invariant
            | AnnotationKind::Assert
            | AnnotationKind::Assume => {}
        }
    }
    let mut bounds = BTreeMap::new();
    if !symbolic && let Some(parameters) = declaration.type_parameters() {
        for parameter in parameters.nodes() {
            let parameter = parameter.as_type_parameter_declaration();
            let ty = lower_type(
                parameter.constraint.ok_or("generic parameters require a scalar constraint")?,
            )?;
            if !matches!(ty, Type::Number | Type::Boolean | Type::String) {
                return Err("generic constraint must be scalar".to_owned());
            }
            bounds.insert(parameter.name().as_identifier().text().to_owned(), ty);
        }
    }
    let signature_type = |node: P<Node>| {
        if node.kind() == Kind::TypeReference {
            let name = node.as_type_reference_node().type_name();
            if name.kind() == Kind::Identifier
                && let Some(ty) = bounds.get(name.as_identifier().text())
            {
                return Ok(*ty);
            }
        }
        scalar_or_named_type(node, file)
    };
    let Some(parameters) = declaration.parameters() else {
        return Err(format!("function {name} has no parameter list"));
    };
    let mut params = Vec::new();
    let mut seen_default = false;
    for parameter in parameters.nodes() {
        if parameter.kind() != Kind::Parameter {
            return Err(format!("unsupported parameter in {name}"));
        }
        if parameter.question_token().is_some() {
            return Err(format!("optional parameters are not supported in {name}"));
        }
        let parameter = parameter.as_parameter_declaration();
        if parameter.dot_dot_dot_token().is_some() {
            return Err(format!("rest parameters are not supported in {name}"));
        }
        let parameter_name = parameter.name();
        if parameter_name.kind() != Kind::Identifier {
            return Err(format!("parameter in {name} must be an identifier"));
        }
        let parameter_name = parameter_name.as_identifier().text().to_owned();
        validate_user_identifier(&parameter_name)?;
        let Some(type_node) = parameter.type_() else {
            return Err(format!("parameter {parameter_name} needs a type annotation"));
        };
        let ty = if symbolic {
            collections::signature(type_node)
        } else if runtime {
            match signature_type(type_node) {
                Ok(ty @ (Type::Number | Type::Boolean | Type::String)) => ty,
                _ => Type::Record,
            }
        } else {
            signature_type(type_node)?
        };
        let default = if let Some(initializer) = parameter.initializer() {
            seen_default = true;
            Some(lower_scalar_literal(initializer, ty)?)
        } else {
            if seen_default {
                return Err(format!(
                    "required parameter {parameter_name} after a default parameter is not supported in {name}"
                ));
            }
            None
        };
        params.push(Param { name: parameter_name, ty, default });
    }
    let Some(type_node) = declaration.type_() else {
        return Err(format!("function {name} needs a return type annotation"));
    };
    let type_node = skip_type_parentheses(type_node);
    let return_type = if symbolic {
        collections::signature(type_node)
    } else if is_promise_type(type_node) {
        if !is_async {
            return Err("Promise return types require an async function".to_owned());
        }
        let arguments = type_node.as_type_reference_node().type_arguments();
        let Some([argument]) = arguments.map(|list| list.nodes()) else {
            return Err("Promise requires exactly one type argument".to_owned());
        };
        signature_type(*argument)?
    } else {
        if is_async {
            return Err(format!("async function {name} must return Promise<T>"));
        }
        signature_type(type_node)?
    };
    if !symbolic
        && params.iter().any(|param| {
            matches!(param.ty, Type::NumberArray | Type::StringArray | Type::BooleanArray)
        })
    {
        return Err(format!("array parameters are not supported in {name}"));
    }
    if !symbolic
        && matches!(return_type, Type::NumberArray | Type::StringArray | Type::BooleanArray)
    {
        return Err(format!("array return types are not supported in {name}"));
    }
    let resolve = |identifier: &str| -> Option<Type> {
        if identifier == "result" {
            return Some(return_type);
        }
        if let Some(parameter) =
            identifier.strip_prefix("old(").and_then(|rest| rest.strip_suffix(')'))
        {
            return params.iter().find(|param| param.name == parameter).map(|param| param.ty);
        }
        params.iter().find(|param| param.name == identifier).map(|param| param.ty)
    };
    requires = requires
        .into_iter()
        .map(|formula| normalize_boolean_equalities(formula, &resolve))
        .collect();
    ensures = ensures
        .into_iter()
        .map(|formula| normalize_boolean_equalities(formula, &resolve))
        .collect();
    let signals = signals
        .into_iter()
        .map(|(formula, span)| (normalize_boolean_equalities(formula, &resolve), span))
        .collect();
    Ok(Function {
        heap,
        collection_query: if symbolic && !defer_collections {
            Some(collections::lower(node, file, &anns, &BTreeMap::new())?)
        } else {
            None
        },
        finite: anns.iter().any(|a| a.kind == AnnotationKind::Finite),
        arithmetic,
        source_name: Some(name.clone()),
        name,
        exported,
        default: is_default,
        is_async,
        params,
        return_type,
        requires,
        ensures,
        requires_spans,
        ensures_spans,
        decreases,
        decreases_span,
        body: Vec::new(),
        trusted,
        verified,
        total,
        never_panics,
        no_throw,
        signals,
        line,
        span: source_span(file, node),
        module_path: None,
        source_hash: Some(file_hash.to_owned()),
    })
}

// A checked, versioned tree for the Node model extractor. Retain all child
// kinds, including unsupported syntax, so no effect disappears on export.
pub(crate) fn model_tree(file: P<SourceFile>) -> Result<serde_json::Value, String> {
    use serde_json::json;
    fn visit(
        file: P<SourceFile>,
        node: P<Node>,
        depth: usize,
    ) -> Result<serde_json::Value, String> {
        if depth > 192 {
            return Err("model tree depth budget exceeded".into());
        }
        let span = source_span(file, node);
        let mut children = Vec::new();
        let mut result = Ok(());
        node.for_each_child(&mut |child| {
            match visit(file, child, depth + 1) {
                Ok(value) => children.push(value),
                Err(e) => result = Err(e),
            }
            result.is_err()
        });
        result?;
        let mut value =
            json!({"kind":format!("{:?}",node.kind()),"line":span.line,"column":span.column});
        value["children"] = serde_json::Value::Array(children);
        if tsrs_ast::is_type_node(node) {
            value["typeOnly"] = json!(true);
        }
        match node.kind() {
            Kind::Identifier => value["text"] = json!(node.as_identifier().text()),
            Kind::StringLiteral => value["text"] = json!(node.as_string_literal().text()),
            Kind::NumericLiteral => value["text"] = json!(node.as_numeric_literal().text()),
            Kind::PrefixUnaryExpression => {
                value["op"] = json!(format!("{:?}", node.as_prefix_unary_expression().operator()));
            }
            Kind::PostfixUnaryExpression => {
                value["op"] = json!(format!("{:?}", node.as_postfix_unary_expression().operator()));
            }
            Kind::VariableDeclarationList => {
                let flags = node.flags() & tsrs_ast::NodeFlags::BlockScoped;
                value["text"] = json!(if flags == tsrs_ast::NodeFlags::Let {
                    "let"
                } else if flags == tsrs_ast::NodeFlags::Const {
                    "const"
                } else {
                    "unsupported"
                });
            }
            _ => {}
        }
        Ok(value)
    }
    let body = file
        .statements
        .nodes()
        .iter()
        .map(|&n| visit(file, n, 0))
        .collect::<Result<Vec<_>, _>>()?;
    let mut tree = json!({"schema":1});
    tree["body"] = serde_json::Value::Array(body);
    Ok(tree)
}

fn source_span(file: P<SourceFile>, node: P<Node>) -> SourceSpan {
    let start = tsrs_scanner::get_token_pos_of_node(node, file, false);
    let end = node.end().source_offset().unwrap_or(start).max(start);
    let (line, character) =
        tsrs_scanner::get_ecma_line_and_utf16_character_of_position(&*file, start);
    SourceSpan { start, end, line: line as u32 + 1, column: character + 1 }
}

pub(super) fn source_hash(text: &str) -> String {
    let digest = Sha256::digest(text.as_bytes());
    let mut out = String::with_capacity(digest.len() * 2);
    for byte in digest {
        let _ = write!(out, "{byte:02x}");
    }
    out
}

fn is_promise_type(node: P<Node>) -> bool {
    if node.kind() != Kind::TypeReference {
        return false;
    }
    let name = node.as_type_reference_node().type_name();
    name.kind() == Kind::Identifier && name.as_identifier().text() == "Promise"
}

fn lower_scalar_literal(node: P<Node>, ty: Type) -> Result<ScalarLiteral, String> {
    match ty {
        Type::Number => {
            let (node, negative) = if node.kind() == Kind::PrefixUnaryExpression {
                let unary = node.as_prefix_unary_expression();
                if unary.operator() != Kind::MinusToken {
                    return Err("numeric default parameter must be a numeric literal".to_owned());
                }
                (unary.operand(), true)
            } else {
                (node, false)
            };
            if node.kind() != Kind::NumericLiteral {
                return Err("numeric default parameter must be a numeric literal".to_owned());
            }
            let value =
                node.as_numeric_literal().text().parse::<i128>().map_err(|_| {
                    "numeric default parameter must be an integer literal".to_owned()
                })?;
            Ok(ScalarLiteral::Number(if negative { -value } else { value }))
        }
        Type::Boolean => match node.kind() {
            Kind::TrueKeyword => Ok(ScalarLiteral::Boolean(true)),
            Kind::FalseKeyword => Ok(ScalarLiteral::Boolean(false)),
            _ => Err("boolean default parameter must be true or false".to_owned()),
        },
        Type::String => string_literal_value(node)
            .map(ScalarLiteral::String)
            .ok_or_else(|| "string default parameter must be a string literal".to_owned()),
        _ => {
            Err("default parameter values are only supported for number, boolean and string"
                .to_owned())
        }
    }
}

fn lower_type(node: P<Node>) -> Result<Type, String> {
    match node.kind() {
        Kind::UnionType => {
            let mut members = node.as_union_type_node().types().nodes().iter().copied();
            let ty = lower_type(members.next().ok_or("empty union")?)?;
            if !matches!(ty, Type::Number | Type::Boolean | Type::String)
                || members.any(|member| lower_type(member) != Ok(ty))
            {
                return Err("union members must share a scalar representation".to_owned());
            }
            Ok(ty)
        }
        Kind::LiteralType => match node.as_literal_type_node().literal().kind() {
            Kind::NumericLiteral => Ok(Type::Number),
            Kind::StringLiteral => Ok(Type::String),
            Kind::TrueKeyword | Kind::FalseKeyword => Ok(Type::Boolean),
            _ => Err("unsupported literal type".to_owned()),
        },
        Kind::NumberKeyword => Ok(Type::Number),
        Kind::BooleanKeyword => Ok(Type::Boolean),
        Kind::StringKeyword => Ok(Type::String),
        Kind::VoidKeyword => Ok(Type::Void),
        Kind::ArrayType => {
            let array = node.as_array_type_node();
            match array.element_type().kind() {
                Kind::NumberKeyword => Ok(Type::NumberArray),
                Kind::StringKeyword => Ok(Type::StringArray),
                Kind::BooleanKeyword => Ok(Type::BooleanArray),
                _ => {
                    Err("only number[], boolean[] and string[] array types are supported"
                        .to_owned())
                }
            }
        }
        Kind::ParenthesizedType => lower_type(node.as_parenthesized_type_node().type_()),
        Kind::TypeReference if is_promise_type(node) => {
            Err("Promise<T> is only supported as an async function return type".to_owned())
        }
        Kind::TypeLiteral => Err("record types are only supported for local variables".to_owned()),
        other => Err(format!("unsupported type {other:?}")),
    }
}

fn scalar_or_named_type(node: P<Node>, file: P<SourceFile>) -> Result<Type, String> {
    let node = skip_type_parentheses(node);
    if node.kind() == Kind::TypeReference {
        let reference = node.as_type_reference_node();
        let name = reference.type_name();
        if name.kind() == Kind::Identifier && reference.type_arguments().is_none() {
            for stmt in file.statements.nodes() {
                if stmt.kind() == Kind::TypeAliasDeclaration {
                    let alias = stmt.as_type_alias_declaration();
                    if alias.type_parameters().is_none()
                        && alias.name().as_identifier().text() == name.as_identifier().text()
                    {
                        return lower_type(alias.type_().ok_or("missing type alias declaration")?);
                    }
                }
                if stmt.kind() == Kind::EnumDeclaration
                    && stmt.as_enum_declaration().name().as_identifier().text()
                        == name.as_identifier().text()
                {
                    let mut ty = None;
                    for member in stmt.as_enum_declaration().members().nodes() {
                        let current = if member
                            .as_enum_member()
                            .initializer()
                            .is_some_and(|v| v.kind() == Kind::StringLiteral)
                        {
                            Type::String
                        } else {
                            Type::Number
                        };
                        if ty.replace(current).is_some_and(|old| old != current) {
                            return Err("mixed enum representations are unsupported".to_owned());
                        }
                    }
                    return ty.ok_or_else(|| "empty enum".to_owned());
                }
            }
        }
    }
    lower_type(node)
}

fn local_interface(node: P<Node>, types: &Types<'_>) -> Option<P<Node>> {
    let node = skip_type_parentheses(node);
    if node.kind() != Kind::TypeReference {
        return None;
    }
    let reference = node.as_type_reference_node();
    let name = reference.type_name();
    if name.kind() != Kind::Identifier {
        return None;
    }
    types.file.statements.nodes().iter().copied().find(|stmt| {
        if stmt.kind() != Kind::InterfaceDeclaration {
            return false;
        }
        let interface = stmt.as_interface_declaration();
        interface.heritage_clauses().is_none()
            && interface.name().as_identifier().text() == name.as_identifier().text()
    })
}

fn record_type_shape(node: P<Node>, types: &Types<'_>) -> Result<BTreeMap<String, Type>, String> {
    let node = skip_type_parentheses(node);
    let mut arguments = BTreeMap::new();
    let members = if let Some(interface) = local_interface(node, types) {
        let interface = interface.as_interface_declaration();
        let params = interface.type_parameters().map_or(&[][..], |list| list.nodes());
        let args =
            node.as_type_reference_node().type_arguments().map_or(&[][..], |list| list.nodes());
        if params.len() != args.len() {
            return Err("interface type argument count mismatch".to_owned());
        }
        for (param, arg) in params.iter().zip(args) {
            arguments.insert(
                param.as_type_parameter_declaration().name().as_identifier().text(),
                scalar_or_named_type(*arg, types.file)?,
            );
        }
        interface.members()
    } else {
        node.as_type_literal_node().members()
    };
    let mut shape = BTreeMap::new();
    for member in members.nodes() {
        if member.kind() != Kind::PropertySignature {
            return Err("record type annotations only support plain scalar properties".to_owned());
        }
        let property = member.as_property_signature_declaration();
        if property.postfix_token().is_some() {
            return Err("optional record properties are not supported".to_owned());
        }
        if (property.modifiers().is_some() && member.modifier_flags() != ModifierFlags::Readonly)
            || property.initializer().is_some()
        {
            return Err("record type annotations only support plain scalar properties".to_owned());
        }
        let name_node = property.name();
        if name_node.kind() != Kind::Identifier {
            return Err("record property names must be identifiers".to_owned());
        }
        let name = name_node.as_identifier().text().to_owned();
        if shape.contains_key(&name) {
            return Err(format!("duplicate record property {name}"));
        }
        let Some(type_node) = property.type_() else {
            return Err(format!("record property {name} needs a type annotation"));
        };
        let argument = if type_node.kind() == Kind::TypeReference {
            let name = type_node.as_type_reference_node().type_name();
            if name.kind() == Kind::Identifier {
                arguments.get(name.as_identifier().text()).copied()
            } else {
                None
            }
        } else {
            None
        };
        let ty = match argument {
            Some(ty) => ty,
            None => scalar_or_named_type(type_node, types.file)?,
        };
        if !matches!(ty, Type::Number | Type::Boolean | Type::String) {
            return Err("record properties must be number, boolean or string".to_owned());
        }
        shape.insert(name, ty);
    }
    if shape.is_empty() {
        return Err("empty record types are not supported".to_owned());
    }
    Ok(shape)
}

fn scalar_constant(node: P<Node>) -> bool {
    matches!(
        node.kind(),
        Kind::NumericLiteral | Kind::TrueKeyword | Kind::FalseKeyword | Kind::StringLiteral
    )
}

// Only erase declarations whose evaluation cannot execute user code.
fn is_data_declaration(node: P<Node>) -> Result<bool, String> {
    if node.kind() == Kind::TypeAliasDeclaration {
        return Ok(true);
    }
    if !matches!(node.kind(), Kind::ClassDeclaration | Kind::EnumDeclaration) {
        return Ok(false);
    }
    if node.modifiers().is_some() {
        return Err("data declarations must be private and unmodified".to_owned());
    }
    if node.kind() == Kind::ClassDeclaration {
        let class = node.as_class_declaration();
        if class.heritage_clauses().is_some()
            || class.type_parameters().is_some()
            || class.members().nodes().is_empty()
        {
            return Err("only standalone classes with scalar fields are supported".to_owned());
        }
        for member in class.members().nodes() {
            if member.kind() == Kind::Constructor && class.members().nodes().len() == 1 {
                let constructor = member.as_constructor_declaration();
                if member.modifiers().is_some()
                    || member.parameters().is_empty()
                    || constructor
                        .body()
                        .is_none_or(|body| !body.as_block().statements().nodes().is_empty())
                {
                    return Err(
                        "constructor requires parameter properties and an empty body".to_owned()
                    );
                }
                for parameter in member.parameters() {
                    let field = parameter.as_parameter_declaration();
                    if !parameter
                        .modifier_flags()
                        .intersects(ModifierFlags::ParameterPropertyModifier)
                        || parameter.modifier_flags().contains(ModifierFlags::Decorator)
                        || field.name().kind() != Kind::Identifier
                        || field.name().as_identifier().text() == "__proto__"
                        || field.initializer().is_some()
                        || parameter.question_token().is_some()
                        || !matches!(
                            lower_type(field.type_().ok_or("missing parameter property type")?)?,
                            Type::Number | Type::Boolean | Type::String
                        )
                    {
                        return Err("constructor requires scalar parameter properties".to_owned());
                    }
                }
                continue;
            }
            if member.kind() != Kind::PropertyDeclaration || member.modifiers().is_some() {
                return Err("class members must be plain fields".to_owned());
            }
            let field = member.as_property_declaration();
            if field.name().kind() != Kind::Identifier
                || field.name().as_identifier().text() == "__proto__"
                || !field.initializer().is_some_and(scalar_constant)
            {
                return Err("class fields require literal scalar initializers".to_owned());
            }
        }
    } else {
        for member in node.as_enum_declaration().members().nodes() {
            let item = member.as_enum_member();
            if item.name().kind() != Kind::Identifier
                || item.initializer().is_some_and(|v| {
                    !matches!(v.kind(), Kind::NumericLiteral | Kind::StringLiteral)
                })
            {
                return Err("enum values must be numeric or string literals".to_owned());
            }
        }
    }
    Ok(true)
}

fn enum_member(name: &str, key: &str, types: &Types<'_>) -> Result<Option<Expr>, String> {
    if types.is_bound(name) {
        return Ok(None);
    }
    for node in types.file.statements.nodes() {
        if node.kind() != Kind::EnumDeclaration {
            continue;
        }
        let declaration = node.as_enum_declaration();
        if declaration.name().as_identifier().text() != name {
            continue;
        }
        let mut next = Some(0_i128);
        for member in declaration.members().nodes() {
            let item = member.as_enum_member();
            let value = match item.initializer() {
                Some(node) => lower_expr(node, types)?,
                None => Expr::Num(NumExpr::Const(next.ok_or("invalid implicit enum value")?)),
            };
            if item.name().as_identifier().text() == key {
                return Ok(Some(value));
            }
            next = match value {
                Expr::Num(NumExpr::Const(n)) => n.checked_add(1),
                _ => None,
            };
        }
    }
    Ok(None)
}

fn class_fields(node: P<Node>, types: &Types<'_>) -> Result<Vec<(String, Expr)>, String> {
    let constructor = node.as_new_expression();
    let name = constructor.expression();
    if name.kind() != Kind::Identifier || types.is_bound(name.as_identifier().text()) {
        return Err("expected a local class constructor".to_owned());
    }
    let class = types
        .file
        .statements
        .nodes()
        .iter()
        .find(|stmt| {
            stmt.kind() == Kind::ClassDeclaration
                && stmt
                    .as_class_declaration()
                    .name()
                    .is_some_and(|id| id.as_identifier().text() == name.as_identifier().text())
        })
        .ok_or("unsupported class constructor")?
        .as_class_declaration();
    let args = constructor.arguments().map_or(&[][..], |list| list.nodes());
    if let [member] = class.members().nodes()
        && member.kind() == Kind::Constructor
    {
        if member.parameters().len() != args.len() {
            return Err("constructor arity mismatch".to_owned());
        }
        return member
            .parameters()
            .iter()
            .zip(args)
            .map(|(parameter, arg)| {
                let field = parameter.as_parameter_declaration();
                let ty = lower_type(field.type_().ok_or("missing parameter property type")?)?;
                let value = lower_expr(*arg, types)?;
                if expr_type(&value, types) != Some(ty) {
                    return Err("constructor argument type mismatch".to_owned());
                }
                Ok((field.name().as_identifier().text().to_owned(), value))
            })
            .collect();
    }
    if !args.is_empty() {
        return Err("implicit constructor takes no arguments".to_owned());
    }
    class
        .members()
        .nodes()
        .iter()
        .map(|member| {
            let field = member.as_property_declaration();
            Ok((
                field.name().as_identifier().text().to_owned(),
                lower_expr(field.initializer().ok_or("missing field initializer")?, types)?,
            ))
        })
        .collect()
}

fn is_literal_generator(node: P<Node>, file: P<SourceFile>) -> Result<bool, String> {
    if node.kind() != Kind::FunctionDeclaration {
        return Ok(false);
    }
    let decl = node.as_function_declaration();
    if decl.asterisk_token().is_none() {
        return Ok(false);
    }
    if node.modifier_flags().contains(ModifierFlags::Export)
        || !annotations_for_node(file, node).is_empty()
        || decl.parameters().is_some_and(|params| !params.nodes().is_empty())
        || decl.body().is_none()
    {
        return Err("only private parameterless literal generators are supported".to_owned());
    }
    generator_values(node, file)?;
    Ok(true)
}

fn generator_values(node: P<Node>, file: P<SourceFile>) -> Result<Vec<P<Node>>, String> {
    let body = node.as_function_declaration().body().ok_or("missing generator body")?;
    let mut values = Vec::new();
    let statements = body.as_block().statements().nodes();
    for (index, statement) in statements.iter().enumerate() {
        if statement.kind() == Kind::ReturnStatement
            && index + 1 == statements.len()
            && statement.as_return_statement().expression().is_some_and(scalar_constant)
            && annotations_for_node(file, *statement).is_empty()
        {
            break;
        }
        if statement.kind() != Kind::ExpressionStatement
            || !annotations_for_node(file, *statement).is_empty()
        {
            return Err("generator must contain only literal yields".to_owned());
        }
        let expr = statement.as_expression_statement().expression();
        if expr.kind() != Kind::YieldExpression
            || expr.as_yield_expression().asterisk_token().is_some()
        {
            return Err("expected a generator yield".to_owned());
        }
        values.push(
            expr.as_yield_expression()
                .expression()
                .filter(|v| scalar_constant(*v))
                .ok_or("generator yield requires a scalar literal")?,
        );
    }
    if values.is_empty() {
        return Err("empty generators are unsupported".to_owned());
    }
    Ok(values)
}

fn lower_object_literal_fields(
    node: P<Node>,
    types: &Types<'_>,
) -> Result<(Vec<(String, Expr)>, BTreeMap<String, Type>), String> {
    let node = skip_type_parentheses(node);
    if node.kind() != Kind::ObjectLiteralExpression {
        return Err("record initializer must be an object literal".to_owned());
    }
    let mut fields = Vec::new();
    let mut shape = BTreeMap::new();
    for property in node.as_object_literal_expression().properties().nodes() {
        let (name, name_value) = match property.kind() {
            Kind::PropertyAssignment => {
                let assignment = property.as_property_assignment();
                if assignment.modifiers().is_some() || assignment.postfix_token().is_some() {
                    return Err("object literal methods are not supported".to_owned());
                }
                let name_node = assignment.name();
                if name_node.kind() != Kind::Identifier {
                    return Err("record property names must be identifiers".to_owned());
                }
                (name_node.as_identifier().text().to_owned(), assignment.initializer())
            }
            Kind::ShorthandPropertyAssignment => {
                let shorthand = property.as_shorthand_property_assignment();
                if shorthand.modifiers().is_some()
                    || shorthand.postfix_token().is_some()
                    || shorthand.equals_token().is_some()
                {
                    return Err("shorthand record properties must be plain identifiers".to_owned());
                }
                let name_node = shorthand.name();
                if name_node.kind() != Kind::Identifier {
                    return Err("record property names must be identifiers".to_owned());
                }
                (name_node.as_identifier().text().to_owned(), name_node)
            }
            _ => return Err("object literal methods and spreads are not supported".to_owned()),
        };
        if name == "__proto__" || shape.contains_key(&name) {
            return Err(format!("duplicate record property {name} or prototype setter"));
        }
        let value = lower_expr(name_value, types)?;
        let value_type = expr_type(&value, types)
            .ok_or_else(|| format!("record property {name} must have a known scalar type"))?;
        if !matches!(value_type, Type::Number | Type::Boolean | Type::String) {
            return Err("record properties must be number, boolean or string".to_owned());
        }
        shape.insert(name.clone(), value_type);
        fields.push((name, value));
    }
    if fields.is_empty() {
        return Err("empty record literals are not supported".to_owned());
    }
    Ok((fields, shape))
}

fn array_spread_copy(
    node: P<Node>,
    types: &Types<'_>,
) -> Result<Option<(StaticOperand<String>, Type)>, String> {
    let node = skip_type_parentheses(node);
    if node.kind() != Kind::ArrayLiteralExpression {
        return Ok(None);
    }
    let elements = node.as_array_literal_expression().elements().nodes();
    if elements.len() != 1 || elements[0].kind() != Kind::SpreadElement {
        return Ok(None);
    }
    let expression = elements[0].as_spread_element().expression();
    let Some(source) = local_operand(expression) else {
        return Err("array spread copy requires a local array variable".to_owned());
    };
    if source.awaits > 0 {
        return Err("awaited array spread copies are not supported".to_owned());
    }
    types.ensure_initialized(&source.value)?;
    let Some(ty) = types.lookup(&source.value) else {
        return Err("array spread copy requires a local array variable".to_owned());
    };
    if !matches!(ty, Type::NumberArray | Type::StringArray | Type::BooleanArray) {
        return Err("array spread copy requires a local array variable".to_owned());
    }
    Ok(Some((source, ty)))
}

enum CollectionInit {
    Map(BTreeMap<String, (String, Type)>),
    Set(BTreeSet<String>),
}

fn collection_type_name(node: P<Node>) -> Option<String> {
    let node = skip_type_parentheses(node);
    if node.kind() != Kind::TypeReference {
        return None;
    }
    let name = node.as_type_reference_node().type_name();
    if name.kind() != Kind::Identifier {
        return None;
    }
    let name = name.as_identifier().text();
    matches!(name, "Map" | "Set").then(|| name.to_owned())
}

fn tuple_type_elements(node: P<Node>, types: &Types<'_>) -> Result<Option<Vec<Type>>, String> {
    let node = skip_type_parentheses(node);
    if node.kind() != Kind::TupleType {
        return Ok(None);
    }
    let elements = node.as_tuple_type_node().elements().nodes();
    if elements.is_empty() {
        return Err("empty tuple types are not supported".to_owned());
    }
    let mut result = Vec::new();
    for element in elements {
        let element = skip_type_parentheses(*element);
        if matches!(element.kind(), Kind::NamedTupleMember | Kind::RestType | Kind::OptionalType) {
            return Err(
                "tuple element names, rest elements and optional elements are not supported"
                    .to_owned(),
            );
        }
        let ty = lower_type(element)?;
        if !matches!(ty, Type::Number | Type::Boolean | Type::String) {
            return Err("tuple elements must be number, boolean or string".to_owned());
        }
        result.push(ty);
    }
    let _ = types;
    Ok(Some(result))
}

fn tuple_element_type(name: &str, argument: P<Node>, types: &Types<'_>) -> Option<Type> {
    let index = array_index(argument).ok()?;
    if index.awaits > 0 {
        return None;
    }
    types.tuple_bindings(name)?.get(index.value).map(|(_, ty)| *ty)
}

fn scalar_literal_key(node: P<Node>, _types: &Types<'_>) -> Result<Option<String>, String> {
    let (node, awaits) = skip_awaits(node);
    if awaits > 0 {
        return Ok(None);
    }
    match node.kind() {
        Kind::StringLiteral => {
            let value =
                string_literal_value(node).ok_or_else(|| "invalid string literal".to_owned())?;
            Ok(Some(format!("s:{value}")))
        }
        Kind::NumericLiteral => {
            let text = node.as_numeric_literal().text();
            let value = text
                .parse::<i128>()
                .map_err(|_| "collection keys must be integer literals".to_owned())?;
            Ok(Some(format!("n:{value}")))
        }
        Kind::PrefixUnaryExpression
            if node.as_prefix_unary_expression().operator() == Kind::MinusToken =>
        {
            let operand = skip_awaits(node.as_prefix_unary_expression().operand()).0;
            if operand.kind() != Kind::NumericLiteral {
                return Ok(None);
            }
            let value = operand
                .as_numeric_literal()
                .text()
                .parse::<i128>()
                .map_err(|_| "collection keys must be integer literals".to_owned())?;
            Ok(Some(format!("n:{}", -value)))
        }
        Kind::TrueKeyword => Ok(Some("b:true".to_owned())),
        Kind::FalseKeyword => Ok(Some("b:false".to_owned())),
        _ => Ok(None),
    }
}

fn collection_constructor(
    node: P<Node>,
    types: &Types<'_>,
) -> Result<Option<(Vec<Stmt>, CollectionInit)>, String> {
    let (inner, awaits) = skip_awaits(node);
    if awaits > 0 || inner.kind() != Kind::NewExpression {
        return Ok(None);
    }
    let new_expression = inner.as_new_expression();
    let callee = new_expression.expression();
    if callee.kind() != Kind::Identifier {
        return Ok(None);
    }
    let name = callee.as_identifier().text();
    if !matches!(name, "Map" | "Set") || types.is_bound(name) {
        return Ok(None);
    }
    let args = new_expression.arguments().map_or(&[][..], |arguments| arguments.nodes());
    if args.len() > 1 {
        return Err(format!("{name} constructor takes at most one array literal argument"));
    }
    let elements = if args.is_empty() {
        &[][..]
    } else {
        let argument = skip_awaits(args[0]).0;
        if argument.kind() != Kind::ArrayLiteralExpression {
            return Err(format!("{name} constructor requires an array literal argument"));
        }
        argument.as_array_literal_expression().elements().nodes()
    };
    match name {
        "Map" => {
            let mut statements = Vec::new();
            let mut entries = BTreeMap::new();
            for pair in elements {
                let pair = skip_awaits(*pair).0;
                if pair.kind() != Kind::ArrayLiteralExpression {
                    return Err("Map constructor entries must be [key, value] arrays".to_owned());
                }
                let parts = pair.as_array_literal_expression().elements().nodes();
                if parts.len() != 2 {
                    return Err(
                        "Map constructor entries must contain exactly two elements".to_owned()
                    );
                }
                let Some(key) = scalar_literal_key(parts[0], types)? else {
                    return Err("Map constructor keys must be scalar literals".to_owned());
                };
                let value = lower_expr(parts[1], types)?;
                let ty = expr_type(&value, types)
                    .ok_or_else(|| "Map values must have a known scalar type".to_owned())?;
                if !matches!(ty, Type::Number | Type::Boolean | Type::String) {
                    return Err("Map values must be number, boolean or string".to_owned());
                }
                let temp = types.fresh("__tsrs_map_value");
                statements.push(Stmt::Let { name: temp.clone(), ty: Some(ty), value });
                types.declare(&temp, ty);
                entries.insert(key, (temp, ty));
            }
            Ok(Some((statements, CollectionInit::Map(entries))))
        }
        "Set" => {
            let mut keys = BTreeSet::new();
            for element in elements {
                let Some(key) = scalar_literal_key(*element, types)? else {
                    return Err("Set constructor elements must be scalar literals".to_owned());
                };
                keys.insert(key);
            }
            Ok(Some((Vec::new(), CollectionInit::Set(keys))))
        }
        _ => Ok(None),
    }
}

enum ArrayMutation {
    Push { source: StaticOperand<String>, value: P<Node> },
    Pop { source: StaticOperand<String>, ty: Type },
}

fn array_mutation_call(node: P<Node>, types: &Types<'_>) -> Result<Option<ArrayMutation>, String> {
    let (mut inner, awaits) = skip_awaits(node);
    loop {
        inner = match inner.kind() {
            Kind::ParenthesizedExpression => inner.as_parenthesized_expression().expression(),
            Kind::NonNullExpression => inner.as_non_null_expression().expression(),
            Kind::AsExpression => inner.as_as_expression().expression(),
            Kind::SatisfiesExpression => inner.as_satisfies_expression().expression(),
            Kind::TypeAssertionExpression => inner.as_type_assertion().expression(),
            _ => break,
        };
    }
    if inner.kind() != Kind::CallExpression {
        return Ok(None);
    }
    let call = inner.as_call_expression();
    let callee = call.expression();
    if callee.kind() != Kind::PropertyAccessExpression {
        return Ok(None);
    }
    let access = callee.as_property_access_expression();
    if access.question_dot_token().is_some() {
        return Err("optional chaining is not supported".to_owned());
    }
    let object = access.expression();
    let property = access.name();
    if object.kind() != Kind::Identifier || property.kind() != Kind::Identifier {
        return Ok(None);
    }
    let Some(source) = local_operand(object) else {
        return Ok(None);
    };
    let Some(ty) = types.lookup(&source.value) else {
        return Ok(None);
    };
    if !matches!(ty, Type::NumberArray | Type::StringArray | Type::BooleanArray) {
        return Ok(None);
    }
    let method = property.as_identifier().text();
    if !matches!(method, "push" | "pop") {
        return Ok(None);
    }
    if awaits > 0 || source.awaits > 0 {
        return Err("awaited array mutations are not supported".to_owned());
    }
    types.ensure_initialized(&source.value)?;
    let args = call.arguments().nodes();
    match method {
        "push" => {
            if args.len() != 1 {
                return Err("array push expects exactly 1 argument".to_owned());
            }
            if args[0].kind() == Kind::SpreadElement {
                return Err("array push does not support spread arguments".to_owned());
            }
            Ok(Some(ArrayMutation::Push { source, value: args[0] }))
        }
        "pop" => {
            if !args.is_empty() {
                return Err("array pop expects no arguments".to_owned());
            }
            Ok(Some(ArrayMutation::Pop { source, ty }))
        }
        _ => Ok(None),
    }
}

fn lower_array_mutation(
    mutation: ArrayMutation,
    destination: Option<String>,
    types: &Types<'_>,
) -> Result<Stmt, String> {
    match mutation {
        ArrayMutation::Push { source, value } => {
            let value = lower_expr(value, types)?;
            Ok(Stmt::ArrayPush { name: source, value, destination })
        }
        ArrayMutation::Pop { source, ty } => Ok(Stmt::ArrayPop { name: source, destination, ty }),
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
                let tuple_name = target.as_identifier().text();
                if types.is_tuple(tuple_name) {
                    return tuple_element_type(tuple_name, access.argument_expression(), types);
                }
                match types.lookup(tuple_name) {
                    Some(Type::StringArray | Type::String) => Some(Type::String),
                    Some(Type::BooleanArray) => Some(Type::Boolean),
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
            } else if is_boolean_array_literal(elements, types) {
                Some(Type::BooleanArray)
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
                if let Some(field_type) = types.record_field(object, property) {
                    return Some(field_type);
                }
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

fn proof_body(
    node: P<Node>,
    body: P<Node>,
    types: &mut Types<'_>,
    function: &Function,
) -> Result<Vec<Stmt>, String> {
    let annotations = types.annotations(node);
    types.predicates = crate::contracts::Predicates::from_annotations(&annotations)?;
    if function.collection_query.is_some() {
        for name in [
            "undefined",
            "NaN",
            "Infinity",
            "Map",
            "Set",
            "Array",
            "Object",
            "Number",
            "TypeError",
            "Symbol",
            "Proxy",
            "Reflect",
        ] {
            if !builtin(name, types) {
                return Err(format!("shadowed builtin {name}"));
            }
        }
        return Ok(Vec::new());
    }
    if function.finite {
        return finite::lower(body, types, function);
    }
    heap::body(body, types, function.heap)
}

fn ghost_bindings(types: &Types<'_>) -> BTreeMap<String, NumExpr> {
    types.ghosts.borrow().iter().flat_map(Clone::clone).collect()
}

fn ghost_statement(text: &str, types: &Types<'_>) -> Result<Stmt, String> {
    let (left, right) = text.split_once('=').ok_or("expected @ghost let name = expression")?;
    let decl = left.trim().strip_prefix("let ");
    let name = decl.unwrap_or(left).trim();
    if name.is_empty()
        || name.starts_with(|c: char| c.is_ascii_digit())
        || !name.chars().all(|c| c == '_' || c.is_ascii_alphanumeric())
        || matches!(name, "true" | "false" | "old" | "result" | "null" | "undefined")
        || types.is_bound(name)
    {
        return Err("invalid or shadowed ghost name".to_owned());
    }
    let bindings = ghost_bindings(types);
    let value = parse_num(right)?.subst(&bindings);
    ensure_num_initialized(&value, types)?;
    let value = Expr::Num(value);
    if decl.is_some() {
        if bindings.contains_key(name) {
            return Err("duplicate ghost binding".to_owned());
        }
        let temp = types.fresh("__ghost");
        types
            .ghosts
            .borrow_mut()
            .last_mut()
            .ok_or("missing ghost scope")?
            .insert(name.to_owned(), NumExpr::Var(temp.clone()));
        Ok(Stmt::Let { name: temp, ty: Some(Type::Number), value })
    } else {
        let Some(NumExpr::Var(temp)) = bindings.get(name) else {
            return Err("unknown ghost binding".to_owned());
        };
        Ok(Stmt::Assign { name: temp.clone(), value })
    }
}

fn lower_block(node: P<Node>, types: &Types<'_>) -> Result<Vec<Stmt>, String> {
    if node.kind() != Kind::Block {
        return Err("expected a block".to_owned());
    }
    let block = node.as_block();
    types.push_scope();
    let result = (|| -> Result<Vec<Stmt>, String> {
        for statement in block.statements().nodes() {
            if statement.kind() == Kind::VariableStatement {
                let declaration_list = statement
                    .as_variable_statement()
                    .declaration_list()
                    .as_variable_declaration_list();
                for declaration in declaration_list.declarations().nodes() {
                    let name_node = declaration.as_variable_declaration().name();
                    if name_node.kind() == Kind::Identifier {
                        types.predeclare(name_node.as_identifier().text())?;
                    } else if name_node.kind() == Kind::ArrayBindingPattern {
                        for name in array_binding_names(name_node)? {
                            types.predeclare(&name)?;
                        }
                    } else if name_node.kind() == Kind::ObjectBindingPattern {
                        for (name, _) in object_binding_entries(name_node)? {
                            types.predeclare(&name)?;
                        }
                    }
                }
            }
        }
        let mut statements = Vec::new();
        let mut rest = block.statements().nodes();
        while let Some((&stmt, tail)) = rest.split_first() {
            let scheduled = protocol::schedule(rest, types, &mut statements)?;
            if scheduled == 0 {
                statements.extend(lower_stmt(stmt, types)?);
                rest = tail;
            } else {
                rest = &rest[scheduled..];
            }
        }
        Ok(statements)
    })();
    types.pop_scope();
    result
}

fn lower_branch(node: P<Node>, types: &Types<'_>) -> Result<Vec<Stmt>, String> {
    lower_stmt(node, types)
}

fn lower_stmt(node: P<Node>, types: &Types<'_>) -> Result<Vec<Stmt>, String> {
    let mut node = node;
    let mut anns = types.annotations(node);
    let mut labels = Vec::new();
    while node.kind() == Kind::LabeledStatement {
        let labeled = node.as_labeled_statement();
        labels.push(labeled.label().as_identifier().text().to_owned());
        node = labeled.statement();
        anns.extend(types.annotations(node));
    }
    let is_loop = matches!(
        node.kind(),
        Kind::WhileStatement
            | Kind::DoStatement
            | Kind::ForStatement
            | Kind::ForOfStatement
            | Kind::ForInStatement
    );
    let target = is_loop || node.kind() == Kind::SwitchStatement;
    if !target && !labels.is_empty() {
        return Err("labels require a loop or switch".to_owned());
    }
    if target {
        types.targets.borrow_mut().push((labels, node.kind()));
    }
    let result = lower_stmt_inner(node, types, &anns);
    if target {
        types.targets.borrow_mut().pop();
    }
    result
}

fn lower_stmt_inner(
    node: P<Node>,
    types: &Types<'_>,
    anns: &[Annotation],
) -> Result<Vec<Stmt>, String> {
    let mut prefix = Vec::new();
    let predicates = &types.predicates;
    for annotation in anns {
        match annotation.kind {
            AnnotationKind::Schedule
            | AnnotationKind::Collections
            | AnnotationKind::Finite
            | AnnotationKind::Predicate => {
                return Err("function annotation inside body".to_owned());
            }
            AnnotationKind::Ghost => prefix.push(ghost_statement(&annotation.text, types)?),
            AnnotationKind::Assert => {
                let formula = attach_bool_formula(
                    crate::contracts::parse_condition(&annotation.text, false, predicates)?,
                    types.file,
                    annotation,
                );
                let formula = formula.subst(&ghost_bindings(types), &BTreeMap::new());
                ensure_bool_initialized(&formula, types)?;
                prefix.push(Stmt::Assert(
                    normalize_boolean_equalities(formula, &|name| types.lookup(name)),
                    annotation.span,
                ));
            }
            AnnotationKind::Assume => {
                let formula = attach_bool_formula(
                    crate::contracts::parse_condition(&annotation.text, false, predicates)?,
                    types.file,
                    annotation,
                );
                let formula = formula.subst(&ghost_bindings(types), &BTreeMap::new());
                ensure_bool_initialized(&formula, types)?;
                prefix.push(Stmt::Assume(
                    normalize_boolean_equalities(formula, &|name| types.lookup(name)),
                    annotation.span,
                ));
            }
            _ => {}
        }
    }
    let mut statements = match node.kind() {
        Kind::VariableStatement => lower_variable_statement(node, types)?,
        Kind::ExpressionStatement => lower_expression_statement(node, types)?,
        Kind::IfStatement => {
            let statement = node.as_if_statement();
            let cond = lower_bool_expr(statement.expression(), types)?;
            let then_branch = lower_branch(statement.then_statement(), types)?;
            let else_branch = match statement.else_statement() {
                Some(else_statement) => lower_branch(else_statement, types)?,
                None => Vec::new(),
            };
            vec![Stmt::If { cond, then_branch, else_branch }]
        }
        Kind::WhileStatement => {
            let statement = node.as_while_statement();
            let cond = lower_bool_expr(statement.expression(), types)?;
            let body = lower_branch(statement.statement(), types)?;
            let annotations = lower_loop_annotations(anns, types)?;
            vec![Stmt::While {
                cond,
                decreases: annotations.decreases.map(Box::new),
                span: types.span(node),
                invariant_spans: annotations.invariant_spans,
                invariant_clauses: annotations.invariant_clauses,
                decreases_span: annotations.decreases_span,
                first_var: None,
                body,
            }]
        }
        Kind::ForStatement => lower_for_statement(node, anns, types)?,
        Kind::DoStatement => lower_do_statement(node, anns, types)?,
        Kind::SwitchStatement => lower_switch_statement(node, types)?,
        Kind::ReturnStatement => vec![match node.as_return_statement().expression() {
            Some(expression) => lower_value_statement(expression, types, |value| {
                Stmt::Return(Some(value), types.span(node))
            })?,
            None => Stmt::Return(None, types.span(node)),
        }],
        Kind::ThrowStatement => {
            let statement = node.as_throw_statement();
            let value = statement.expression();
            let expression = if value.kind() == Kind::ObjectLiteralExpression {
                Expr::Record(lower_object_literal_fields(value, types)?.0)
            } else {
                lower_expr(value, types)?
            };
            vec![Stmt::Throw(expression)]
        }
        Kind::TryStatement => {
            let statement = node.as_try_statement();
            let try_block = lower_branch(statement.try_block(), types)?;
            let mut catch_param_type = None;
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
                            let name_node = declaration.name();
                            if name_node.kind() != Kind::Identifier {
                                return Err("catch parameter must be an identifier".to_owned());
                            }
                            let name = name_node.as_identifier().text().to_owned();
                            validate_user_identifier(&name)?;
                            if let Some(type_node) = declaration.type_() {
                                catch_param_type = lower_type(type_node).ok();
                            }
                            Some(name)
                        }
                        None => None,
                    };
                    if let Some(name) = &catch_param
                        && types.is_bound(name)
                    {
                        return Err(format!("catch parameter {name} shadows an existing variable"));
                    }
                    types.push_scope();
                    if let Some(name) = &catch_param
                        && let Some(ty) = catch_param_type
                    {
                        types.declare(name, ty);
                    }
                    if let Some(name) = &catch_param {
                        types.catches.borrow_mut().push(name.clone());
                    }
                    let catch_block = lower_branch(catch_clause.block(), types);
                    if catch_param.is_some() {
                        types.catches.borrow_mut().pop();
                    }
                    types.pop_scope();
                    let catch_block = catch_block?;
                    (catch_param, Some(catch_block))
                }
                None => (None, None),
            };
            let finally_block = match statement.finally_block() {
                Some(block)
                    if block.end().source_offset().unwrap_or(0)
                        > block.pos().source_offset().unwrap_or(0) =>
                {
                    lower_branch(block, types)?
                }
                _ => Vec::new(),
            };
            if catch_block.is_none() && finally_block.is_empty() {
                return Err("try without catch or finally is not supported".to_owned());
            }
            vec![Stmt::Try { try_block, catch_param, catch_block, finally_block }]
        }
        Kind::Block => vec![Stmt::Block(lower_block(node, types)?)],
        Kind::EmptyStatement
        | Kind::DebuggerStatement
        | Kind::NotEmittedStatement
        | Kind::TypeAliasDeclaration
        | Kind::InterfaceDeclaration
        | Kind::ImportDeclaration
        | Kind::ExportDeclaration
        | Kind::ExportAssignment
        | Kind::NamespaceExportDeclaration => Vec::new(),
        Kind::ForInStatement => lower_for_in_statement(node, anns, types)?,
        Kind::ForOfStatement => lower_for_of_statement(node, anns, types)?,
        Kind::BreakStatement | Kind::ContinueStatement => {
            let breaking = node.kind() == Kind::BreakStatement;
            let label = if breaking {
                node.as_break_statement().label()
            } else {
                node.as_continue_statement().label()
            };
            let mut depth = 0;
            if let Some(label) = label {
                let targets = types.targets.borrow();
                let index = targets
                    .iter()
                    .rposition(|(names, _)| {
                        names.iter().any(|name| name == label.as_identifier().text())
                    })
                    .ok_or("unknown jump target")?;
                let kind = targets[index].1;
                if !breaking && kind == Kind::SwitchStatement {
                    return Err("continue requires a loop".to_owned());
                }
                let crossed = &targets[index + 1..];
                depth = crossed.iter().filter(|(_, kind)| *kind != Kind::SwitchStatement).count();
                if (breaking && crossed.iter().any(|(_, kind)| *kind == Kind::SwitchStatement))
                    || (depth > 0
                        && targets[index..].iter().any(|(_, kind)| {
                            !matches!(
                                kind,
                                Kind::WhileStatement | Kind::DoStatement | Kind::ForStatement
                            )
                        }))
                {
                    return Err("nested jumps require while, do or classic for loops".to_owned());
                }
            }
            vec![if depth > 0 {
                Stmt::Jump { depth, breaking }
            } else if breaking {
                Stmt::Break
            } else {
                Stmt::Continue
            }]
        }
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

fn array_binding_names(name_node: P<Node>) -> Result<Vec<String>, String> {
    if name_node.kind() != Kind::ArrayBindingPattern {
        return Err("expected an array binding pattern".to_owned());
    }
    let pattern = name_node.as_binding_pattern();
    let mut names = Vec::new();
    for element in pattern.elements().nodes() {
        if element.kind() != Kind::BindingElement {
            return Err("array destructuring elements must be identifiers".to_owned());
        }
        let binding = element.as_binding_element();
        if binding.dot_dot_dot_token().is_some() {
            return Err("rest elements in array destructuring are not supported".to_owned());
        }
        if binding.initializer().is_some() {
            return Err("defaults in array destructuring are not supported".to_owned());
        }
        if binding.property_name().is_some() {
            return Err("nested array destructuring is not supported".to_owned());
        }
        let Some(name_node) = binding.name() else {
            return Err("array destructuring holes are not supported".to_owned());
        };
        if name_node.kind() != Kind::Identifier {
            return Err("nested array destructuring is not supported".to_owned());
        }
        let name = name_node.as_identifier().text().to_owned();
        validate_user_identifier(&name)?;
        names.push(name);
    }
    if names.is_empty() {
        return Err("empty array destructuring patterns are not supported".to_owned());
    }
    Ok(names)
}

fn object_binding_entries(name_node: P<Node>) -> Result<Vec<(String, String)>, String> {
    if name_node.kind() != Kind::ObjectBindingPattern {
        return Err("expected an object binding pattern".to_owned());
    }
    let pattern = name_node.as_binding_pattern();
    let mut entries = Vec::new();
    for element in pattern.elements().nodes() {
        if element.kind() != Kind::BindingElement {
            return Err("object destructuring elements must be identifiers".to_owned());
        }
        let binding = element.as_binding_element();
        if binding.dot_dot_dot_token().is_some() {
            return Err("rest elements in object destructuring are not supported".to_owned());
        }
        if binding.initializer().is_some() {
            return Err("defaults in object destructuring are not supported".to_owned());
        }
        let Some(name_node) = binding.name() else {
            return Err("object destructuring holes are not supported".to_owned());
        };
        if name_node.kind() != Kind::Identifier {
            return Err("nested object destructuring is not supported".to_owned());
        }
        let target = name_node.as_identifier().text().to_owned();
        validate_user_identifier(&target)?;
        let key = match binding.property_name() {
            Some(property) if property.kind() == Kind::Identifier => {
                property.as_identifier().text().to_owned()
            }
            Some(_) => return Err("object destructuring keys must be identifiers".to_owned()),
            None => target.clone(),
        };
        entries.push((target, key));
    }
    if entries.is_empty() {
        return Err("empty object destructuring patterns are not supported".to_owned());
    }
    Ok(entries)
}

fn scalar_field_value(temp_name: &str, ty: Type) -> Result<Expr, String> {
    match ty {
        Type::Number => Ok(Expr::Num(NumExpr::Var(temp_name.to_owned()))),
        Type::Boolean => Ok(Expr::Bool(BoolExpr::Var(temp_name.to_owned()))),
        Type::String => Ok(Expr::Var(temp_name.to_owned())),
        other => Err(format!("record field has unsupported type {other:?}")),
    }
}

fn lower_object_destructuring(
    declaration: &tsrs_ast::VariableDeclaration,
    name_node: P<Node>,
    types: &Types<'_>,
) -> Result<Vec<Stmt>, String> {
    let entries = object_binding_entries(name_node)?;
    let Some(initializer) = declaration.initializer() else {
        return Err("object destructuring declaration needs an initializer".to_owned());
    };
    let (inner, awaits) = skip_awaits(initializer);
    if awaits > 0 {
        return Err("awaited object destructuring initializers are not supported".to_owned());
    }
    if inner.kind() == Kind::ConditionalExpression {
        return Err("conditional object destructuring initializers are not supported".to_owned());
    }
    let annotation = match declaration.type_() {
        Some(type_node)
            if skip_type_parentheses(type_node).kind() == Kind::TypeLiteral
                || local_interface(type_node, types).is_some() =>
        {
            Some(record_type_shape(type_node, types)?)
        }
        Some(_) => {
            return Err(
                "object destructuring type annotations must be object type literals".to_owned()
            );
        }
        None => None,
    };
    let mut statements = Vec::new();
    let (shape, field_bindings) = if inner.kind() == Kind::ObjectLiteralExpression {
        let (fields, shape) = lower_object_literal_fields(inner, types)?;
        let mut bindings = BTreeMap::new();
        for (field, value) in fields {
            let ty = *shape
                .get(&field)
                .ok_or_else(|| format!("record property {field} has no known type"))?;
            let temp = types.fresh(&format!("__tsrs_object_destructure_{field}"));
            statements.push(Stmt::Let { name: temp.clone(), ty: Some(ty), value });
            types.declare(&temp, ty);
            bindings.insert(field, (temp, ty));
        }
        (shape, bindings)
    } else if inner.kind() == Kind::Identifier {
        let record_name = inner.as_identifier().text().to_owned();
        types.ensure_initialized(&record_name)?;
        if types.lookup(&record_name) != Some(Type::Record) {
            return Err(
                "object destructuring initializer must be an object literal or local record variable"
                    .to_owned(),
            );
        }
        let shape = types
            .record_shape(&record_name)
            .ok_or_else(|| format!("record {record_name} has no field layout"))?;
        let mut bindings = BTreeMap::new();
        for field in shape.keys() {
            let (temp, ty) = types
                .record_field_binding(&record_name, field)
                .ok_or_else(|| format!("record {record_name} has no bound field {field}"))?;
            bindings.insert(field.clone(), (temp, ty));
        }
        (shape, bindings)
    } else {
        return Err(
            "object destructuring initializer must be an object literal or local record variable"
                .to_owned(),
        );
    };
    if let Some(annotation) = &annotation {
        for (field, ty) in annotation {
            match shape.get(field) {
                Some(actual) if actual == ty => {}
                _ => {
                    return Err(format!(
                        "object destructuring annotation for {field} does not match the initializer"
                    ));
                }
            }
        }
    }
    for (target, key) in entries {
        let Some((temp, ty)) = field_bindings.get(&key) else {
            return Err(format!("object destructuring has no property {key}"));
        };
        if let Some(annotation) = &annotation
            && let Some(annotated) = annotation.get(&key)
            && annotated != ty
        {
            return Err(format!(
                "object destructuring annotation for {key} does not match the initializer"
            ));
        }
        let value = scalar_field_value(temp, *ty)?;
        statements.push(Stmt::Let { name: target.clone(), ty: Some(*ty), value });
        types.declare(&target, *ty);
    }
    Ok(statements)
}

fn promise_argument(node: P<Node>, method: &str, types: &Types<'_>) -> Option<P<Node>> {
    if node.kind() != Kind::CallExpression {
        return None;
    }
    let call = node.as_call_expression();
    let callee = call.expression();
    if callee.kind() != Kind::PropertyAccessExpression || call.arguments().nodes().len() != 1 {
        return None;
    }
    let access = callee.as_property_access_expression();
    (access.question_dot_token().is_none()
        && access.expression().kind() == Kind::Identifier
        && access.expression().as_identifier().text() == "Promise"
        && access.name().kind() == Kind::Identifier
        && access.name().as_identifier().text() == method
        && builtin("Promise", types))
    .then(|| call.arguments().nodes()[0])
}

fn lower_array_destructuring(
    declaration: &tsrs_ast::VariableDeclaration,
    name_node: P<Node>,
    types: &Types<'_>,
) -> Result<Vec<Stmt>, String> {
    let names = array_binding_names(name_node)?;
    let Some(initializer) = declaration.initializer() else {
        return Err("array destructuring declaration needs an initializer".to_owned());
    };
    let (inner, awaits) = skip_awaits(initializer);
    if awaits > 0
        && let Some(array) = promise_argument(inner, "allSettled", types)
    {
        return protocol::all_settled(array, &names, types);
    }
    let inner = if awaits > 0 {
        promise_argument(inner,"all",types).filter(|array|array.kind()==Kind::ArrayLiteralExpression)
            .ok_or("awaited array destructuring initializers are not supported except Promise.all literals")?
    } else {
        inner
    };
    if inner.kind() == Kind::ConditionalExpression {
        return Err("conditional array destructuring initializers are not supported".to_owned());
    }
    let mut tuple_annotation = None;
    let mut array_annotation = None;
    if let Some(type_node) = declaration.type_() {
        if let Some(elements) = tuple_type_elements(type_node, types)? {
            if elements.len() != names.len() {
                return Err(
                    "tuple destructuring annotation length must match the pattern".to_owned()
                );
            }
            tuple_annotation = Some(elements);
        } else {
            array_annotation = Some(lower_type(type_node)?);
        }
    }
    if inner.kind() == Kind::Identifier {
        let tuple_name = inner.as_identifier().text();
        types.ensure_initialized(tuple_name)?;
        if let Some(bindings) = types.tuple_bindings(tuple_name) {
            if array_annotation.is_some() {
                return Err("tuple destructuring cannot use an array type annotation".to_owned());
            }
            if names.len() > bindings.len() {
                return Err("destructuring pattern has more elements than the tuple".to_owned());
            }
            let mut statements = Vec::new();
            for (index, name) in names.iter().enumerate() {
                let (temp, ty) = bindings[index].clone();
                if let Some(annotation) = &tuple_annotation
                    && annotation[index] != ty
                {
                    return Err(format!(
                        "tuple destructuring annotation for element {index} does not match"
                    ));
                }
                let value = scalar_field_value(&temp, ty)?;
                statements.push(Stmt::Let { name: name.clone(), ty: Some(ty), value });
                types.declare(name, ty);
            }
            return Ok(statements);
        }
    }
    if inner.kind() == Kind::ArrayLiteralExpression {
        let elements = inner.as_array_literal_expression().elements().nodes();
        if names.len() > elements.len() {
            return Err("destructuring pattern has more elements than the array literal".to_owned());
        }
        let mut statements = Vec::new();
        let mut temps = Vec::new();
        for element in elements {
            let value = if awaits > 0 {
                protocol::all_value(*element, types)?
            } else {
                lower_expr(*element, types)?
            };
            let ty = expr_type(&value, types).ok_or_else(|| {
                "destructured array elements must have a known scalar type".to_owned()
            })?;
            if !matches!(ty, Type::Number | Type::Boolean | Type::String) {
                return Err(
                    "destructured array elements must be number, boolean or string".to_owned()
                );
            }
            let temp = types.fresh("__tsrs_destructure_element");
            statements.push(Stmt::Let { name: temp.clone(), ty: Some(ty), value });
            types.declare(&temp, ty);
            temps.push((temp, ty));
        }
        if let Some(annotation) = &array_annotation {
            let expected = match annotation {
                Type::NumberArray => Type::Number,
                Type::StringArray => Type::String,
                Type::BooleanArray => Type::Boolean,
                other => {
                    return Err(format!(
                        "destructuring type annotation of type {other:?} is not supported"
                    ));
                }
            };
            if temps.iter().any(|(_, ty)| *ty != expected) {
                return Err(
                    "destructuring type annotation does not match the array literal".to_owned()
                );
            }
        }
        for (index, name) in names.iter().enumerate() {
            let (temp, ty) = temps[index].clone();
            if let Some(annotation) = &tuple_annotation
                && annotation[index] != ty
            {
                return Err(format!(
                    "tuple destructuring annotation for element {index} does not match"
                ));
            }
            let value = scalar_field_value(&temp, ty)?;
            statements.push(Stmt::Let { name: name.clone(), ty: Some(ty), value });
            types.declare(name, ty);
        }
        return Ok(statements);
    }
    if tuple_annotation.is_some() {
        return Err("tuple destructuring requires a tuple or array literal".to_owned());
    }
    let value = lower_expr(initializer, types)?;
    let mut statements = Vec::new();
    let temp_ty = match &value {
        Expr::Var(name)
            if matches!(
                types.lookup(name),
                Some(Type::NumberArray | Type::StringArray | Type::BooleanArray)
            ) =>
        {
            None
        }
        Expr::Array(elements) if names.len() <= elements.len() => Some(Type::NumberArray),
        Expr::StringArray(elements) if names.len() <= elements.len() => Some(Type::StringArray),
        Expr::BoolArray(elements) if names.len() <= elements.len() => Some(Type::BooleanArray),
        Expr::StringArray(_) | Expr::Array(_) | Expr::BoolArray(_) => {
            return Err("destructuring pattern has more elements than the array literal".to_owned());
        }
        Expr::StringSplit { .. } => Some(Type::StringArray),
        _ => {
            return Err(
                "array destructuring initializer must be an array literal or local array variable"
                    .to_owned(),
            );
        }
    };
    let (source, source_type) = if let Some(array_type) = temp_ty {
        let source = types.fresh("__tsrs_destructure");
        statements.push(Stmt::Let { name: source.clone(), ty: Some(array_type), value });
        types.declare(&source, array_type);
        (source, array_type)
    } else {
        let Expr::Var(name) = &value else {
            unreachable!("checked array variable above");
        };
        let source_type = types.lookup(name).expect("array variable has a known type");
        (name.clone(), source_type)
    };
    if let Some(annotation) = array_annotation
        && annotation != source_type
    {
        return Err(format!(
            "destructuring type annotation does not match initializer type {source_type:?}"
        ));
    }
    let element_type = match source_type {
        Type::NumberArray => Type::Number,
        Type::StringArray => Type::String,
        Type::BooleanArray => Type::Boolean,
        other => {
            return Err(format!("cannot destructure array of type {other:?}"));
        }
    };
    for (index, name) in names.into_iter().enumerate() {
        let name_operand = StaticOperand { value: source.clone(), awaits: 0 };
        let index_operand = StaticOperand { value: index, awaits: 0 };
        let value = match source_type {
            Type::NumberArray => {
                Expr::Num(NumExpr::Index { name: name_operand, index: index_operand })
            }
            Type::StringArray => Expr::Index { name: name_operand, index: index_operand },
            Type::BooleanArray => {
                Expr::Bool(BoolExpr::ArrayIndex { name: name_operand, index: index_operand })
            }
            _ => unreachable!("element type checked above"),
        };
        statements.push(Stmt::Let { name: name.clone(), ty: Some(element_type), value });
        types.declare(&name, element_type);
    }
    Ok(statements)
}

fn lower_variable_declaration_list(node: P<Node>, types: &Types<'_>) -> Result<Vec<Stmt>, String> {
    let list = node.as_variable_declaration_list();
    let mut statements = Vec::new();
    for declaration in list.declarations().nodes() {
        let declaration = declaration.as_variable_declaration();
        let name_node = declaration.name();
        if name_node.kind() == Kind::ArrayBindingPattern {
            statements.extend(lower_array_destructuring(declaration, name_node, types)?);
            continue;
        }
        if name_node.kind() == Kind::ObjectBindingPattern {
            statements.extend(lower_object_destructuring(declaration, name_node, types)?);
            continue;
        }
        if name_node.kind() != Kind::Identifier {
            return Err("destructuring declarations are not supported".to_owned());
        }
        let name = name_node.as_identifier().text().to_owned();
        validate_user_identifier(&name)?;
        if types.ghosts.borrow().iter().any(|scope| scope.contains_key(&name)) {
            return Err("local shadows ghost binding".to_owned());
        }
        let Some(initializer) = declaration.initializer() else {
            return Err(format!("variable {name} needs an initializer"));
        };
        if protocol::declaration(&name, initializer, types, &mut statements)? {
            continue;
        }
        if let Some(address) = heap::allocate(initializer, types, &mut statements)? {
            statements.push(heap::declare(&name, address, types)?);
            continue;
        }
        let mut record_annotation = None;
        let mut collection_annotation: Option<String> = None;
        let tuple_annotation = match declaration.type_() {
            Some(type_node) => tuple_type_elements(type_node, types)?,
            None => None,
        };
        let ty = match declaration.type_() {
            Some(_) if tuple_annotation.is_some() => Some(Type::Record),
            Some(type_node)
                if skip_type_parentheses(type_node).kind() == Kind::TypeLiteral
                    || local_interface(type_node, types).is_some() =>
            {
                record_annotation = Some(record_type_shape(type_node, types)?);
                Some(Type::Record)
            }
            Some(type_node) if collection_type_name(type_node).is_some() => {
                collection_annotation = collection_type_name(type_node);
                Some(Type::Record)
            }
            Some(type_node) => Some(scalar_or_named_type(type_node, types.file)?),
            None => None,
        };
        let initializer_kind = skip_awaits(initializer).0.kind();
        if let Some(element_types) = tuple_annotation {
            let (literal, awaits) = skip_awaits(initializer);
            if awaits > 0 || literal.kind() != Kind::ArrayLiteralExpression {
                return Err("tuple initializer must be an array literal".to_owned());
            }
            let elements = literal.as_array_literal_expression().elements().nodes();
            if elements.len() != element_types.len() {
                return Err(format!(
                    "tuple initializer for {name} must have exactly {} elements",
                    element_types.len()
                ));
            }
            let mut tuple_fields = Vec::with_capacity(element_types.len());
            for (index, (element, expected)) in
                elements.iter().zip(element_types.iter()).enumerate()
            {
                if element.kind() == Kind::SpreadElement {
                    return Err("tuple elements cannot use spread".to_owned());
                }
                let value = lower_expr(*element, types)?;
                let actual = expr_type(&value, types).ok_or_else(|| {
                    format!("tuple element {index} must have a known scalar type")
                })?;
                if actual != *expected {
                    return Err(format!(
                        "tuple element {index} for {name} does not match its type annotation"
                    ));
                }
                let temp = types.fresh(&format!("__tsrs_tuple_{name}_{index}"));
                statements.push(Stmt::Let { name: temp.clone(), ty: Some(*expected), value });
                types.declare(&temp, *expected);
                tuple_fields.push((temp, *expected));
            }
            types.declare_tuple(&name, tuple_fields);
            continue;
        }
        if let Some(mutation) = array_mutation_call(initializer, types)? {
            let result_ty = match &mutation {
                ArrayMutation::Push { .. } => Type::Number,
                ArrayMutation::Pop { ty, .. } => *ty,
            };
            let result_ty = match result_ty {
                Type::NumberArray => Type::Number,
                Type::StringArray => Type::String,
                Type::BooleanArray => Type::Boolean,
                other => other,
            };
            if let Some(annotation) = ty
                && annotation != result_ty
            {
                return Err(format!(
                    "array mutation result for {name} does not match its type annotation"
                ));
            }
            types.declare(&name, result_ty);
            statements.push(lower_array_mutation(mutation, Some(name), types)?);
            continue;
        }
        if let Some((source, source_ty)) = array_spread_copy(initializer, types)? {
            if let Some(annotation) = ty
                && annotation != source_ty
            {
                return Err(format!("array copy for {name} does not match its type annotation"));
            }
            types.declare(&name, source_ty);
            statements.push(Stmt::ArrayCopy { source, destination: name, ty: source_ty });
            continue;
        }
        if let Some((mut init_statements, collection)) = collection_constructor(initializer, types)?
        {
            if record_annotation.is_some() {
                return Err("collection initializers cannot use record type annotations".to_owned());
            }
            let expected = match &collection {
                CollectionInit::Map(_) => "Map",
                CollectionInit::Set(_) => "Set",
            };
            if let Some(annotation) = &collection_annotation
                && annotation != expected
            {
                return Err(format!(
                    "collection initializer for {name} does not match its {annotation} annotation"
                ));
            }
            if let Some(annotation) = ty
                && annotation != Type::Record
            {
                return Err(format!(
                    "collection initializer for {name} does not match its type annotation"
                ));
            }
            match collection {
                CollectionInit::Map(entries) => types.declare_map(&name, entries),
                CollectionInit::Set(keys) => types.declare_set(&name, keys),
            }
            statements.append(&mut init_statements);
            continue;
        }
        if initializer.kind() == Kind::Identifier {
            let source = initializer.as_identifier().text();
            if let Some(id) = types.allocation(source) {
                if types.rebound.borrow().contains(&id) {
                    return Err("cannot alias a reassigned record".to_owned());
                }
                let shape = types.record_shape(source).ok_or("missing record layout")?;
                if ty.is_some_and(|ty| ty != Type::Record)
                    || collection_annotation.is_some()
                    || record_annotation.is_some_and(|annotation| annotation != shape)
                {
                    return Err("record alias has incompatible type".to_owned());
                }
                let index = types.record_scope_index(source).ok_or("missing record scope")?;
                let fields = types.record_fields.borrow()[index][source].clone();
                let order = types.record_keys(source).ok_or("missing record order")?;
                types.aliased.borrow_mut().insert(id);
                types.declare_record(&name, shape, fields, order);
                continue;
            }
        }
        if initializer_kind == Kind::ObjectLiteralExpression
            || (initializer_kind == Kind::NewExpression && ty.is_none())
            || ty == Some(Type::Record)
        {
            let (fields, shape) = if initializer.kind() == Kind::NewExpression {
                let fields = class_fields(initializer, types)?;
                let shape = fields
                    .iter()
                    .map(|(key, value)| {
                        Ok((key.clone(), expr_type(value, types).ok_or("invalid field type")?))
                    })
                    .collect::<Result<BTreeMap<_, _>, String>>()?;
                (fields, shape)
            } else {
                lower_object_literal_fields(initializer, types)?
            };
            if let Some(annotation) = record_annotation
                && annotation != shape
            {
                return Err(format!("record initializer for {name} does not match its annotation"));
            }
            let mut record_fields = BTreeMap::new();
            let mut record_order = Vec::new();
            for (field, value) in fields {
                record_order.push(field.clone());
                let field_type = *shape
                    .get(&field)
                    .ok_or_else(|| format!("record property {field} has no known type"))?;
                let temp = types.fresh(&format!("__tsrs_record_{name}_{field}"));
                statements.push(Stmt::Let { name: temp.clone(), ty: Some(field_type), value });
                types.declare(&temp, field_type);
                record_fields.insert(field, (temp, field_type));
            }
            types.declare_record(&name, shape, record_fields, record_order);
            continue;
        }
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
                Type::NumberArray | Type::StringArray | Type::BooleanArray | Type::Record => {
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
            types.declare(&name, ty);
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
        if types.arithmetic == crate::ir::Arithmetic::Nonlinear
            && types.heap.borrow().is_some()
            && initializer_kind == Kind::ArrayLiteralExpression
        {
            return Err("dynamic SMT arrays are reserved for heap storage".to_owned());
        }
        let inferred = ty.or_else(|| infer_expr_type(initializer, types));
        let value = lower_expr(initializer, types)?;
        if let Some(inferred) = inferred.or_else(|| expr_type(&value, types)) {
            types.declare(&name, inferred);
        }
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
    if let Some((rejected, value)) = protocol::awaited(node, types)? {
        return Ok(if rejected { Stmt::Throw(value) } else { statement(value) });
    }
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
    if let Some(body) = protocol::statement(expression, types)? {
        return Ok(body);
    }
    lower_expression_node(expression, types)
}

fn lower_expression_node(expression: P<Node>, types: &Types<'_>) -> Result<Vec<Stmt>, String> {
    let expression = if expression.kind() == Kind::ParenthesizedExpression {
        expression.as_parenthesized_expression().expression()
    } else {
        expression
    };
    if let Some(mutation) = array_mutation_call(expression, types)? {
        return Ok(vec![lower_array_mutation(mutation, None, types)?]);
    }
    if expression.kind() == Kind::BinaryExpression {
        let binary = expression.as_binary_expression();
        let operator = binary.operator_token().kind();
        if operator == Kind::EqualsToken {
            let left = binary.left();
            if let Some(stmts) = heap::write(left, binary.right(), types)? {
                return Ok(stmts);
            }
            if left.kind() == Kind::Identifier {
                let name = left.as_identifier().text().to_owned();
                types.ensure_initialized(&name)?;
                if types.lookup(&name) == Some(Type::Record) {
                    let shape = types
                        .record_shape(&name)
                        .ok_or_else(|| format!("record {name} has no field layout"))?;
                    if let Some(id) = types.allocation(&name) {
                        if types.aliased.borrow().contains(&id) {
                            return Err("cannot reassign an aliased record".to_owned());
                        }
                        types.rebound.borrow_mut().insert(id);
                    }
                    let (fields, rhs_shape) = lower_object_literal_fields(binary.right(), types)?;
                    if rhs_shape != shape {
                        return Err(format!(
                            "record assignment to {name} must provide the same fields and types"
                        ));
                    }
                    let mut statements = Vec::new();
                    let mut updates = Vec::new();
                    for (field, value) in fields {
                        let ty = *shape
                            .get(&field)
                            .ok_or_else(|| format!("record property {field} has no known type"))?;
                        let temp = types.fresh(&format!("__tsrs_record_assign_{name}_{field}"));
                        statements.push(Stmt::Let { name: temp.clone(), ty: Some(ty), value });
                        types.declare(&temp, ty);
                        let Some((old, old_ty)) = types.record_field_binding(&name, &field) else {
                            return Err(format!("record {name} has no bound field {field}"));
                        };
                        if old_ty != ty {
                            return Err(format!("record field {name}.{field} changed its type"));
                        }
                        let value = match ty {
                            Type::Number => Expr::Num(NumExpr::Var(temp)),
                            Type::Boolean => Expr::Bool(BoolExpr::Var(temp)),
                            Type::String => Expr::Var(temp),
                            other => {
                                return Err(format!(
                                    "record field {name}.{field} has unsupported type {other:?}"
                                ));
                            }
                        };
                        updates.push(Stmt::Assign { name: old, value });
                    }
                    statements.extend(updates);
                    return Ok(statements);
                }
                return Ok(vec![lower_value_statement(binary.right(), types, |value| {
                    Stmt::Assign { name: name.clone(), value }
                })?]);
            }
            if left.kind() == Kind::PropertyAccessExpression {
                let access = left.as_property_access_expression();
                if access.expression().kind() == Kind::Identifier
                    && access.name().kind() == Kind::Identifier
                    && let Some((name, _)) = types.record_field_binding(
                        access.expression().as_identifier().text(),
                        access.name().as_identifier().text(),
                    )
                {
                    return Ok(vec![lower_value_statement(binary.right(), types, |value| {
                        Stmt::Assign { name: name.clone(), value }
                    })?]);
                }
            }
            if left.kind() == Kind::ElementAccessExpression {
                let access = left.as_element_access_expression();
                let Some(name) = local_operand(access.expression()) else {
                    return Err("array assignment target must be an identifier".to_owned());
                };
                types.ensure_initialized(&name.value)?;
                if types.is_tuple(&name.value) {
                    return Err("tuple elements cannot be assigned".to_owned());
                }
                let argument = access.argument_expression();
                let array_type = types.lookup(&name.value);
                if matches!(array_type, Some(Type::NumberArray | Type::BooleanArray)) {
                    if let Some(index) = try_array_index_literal(argument)? {
                        return Ok(vec![lower_value_statement(binary.right(), types, |value| {
                            Stmt::AssignIndex { name: name.clone(), index, value }
                        })?]);
                    }
                    if name.awaits > 0 || skip_awaits(argument).1 > 0 {
                        return Err("awaited dynamic array indices are not supported".to_owned());
                    }
                    let index_expr = lower_num_expr(argument, types)?;
                    let temp = types.fresh("__tsrs_index");
                    let mut statements = vec![Stmt::Let {
                        name: temp.clone(),
                        ty: Some(Type::Number),
                        value: Expr::Num(index_expr),
                    }];
                    types.declare(&temp, Type::Number);
                    let span = types.span(expression);
                    statements.push(lower_value_statement(binary.right(), types, |value| {
                        Stmt::AssignDynamicIndex {
                            name: name.clone(),
                            index: Box::new(NumExpr::Var(temp.clone())),
                            value,
                            span,
                        }
                    })?);
                    return Ok(statements);
                }
                let index = array_index(argument)?;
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
            types.ensure_initialized(&name)?;
            let right = lower_num_expr(binary.right(), types)?;
            let current = NumExpr::Var(name.clone());
            let value = match operator {
                Kind::PlusEqualsToken => NumExpr::add(current, right),
                Kind::MinusEqualsToken => NumExpr::sub(current, right),
                Kind::AsteriskEqualsToken => NumExpr::mul(current, right),
                Kind::SlashEqualsToken => NumExpr::div_at(current, right, types.span(expression)),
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
            types.ensure_initialized(&name)?;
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
        types.ensure_initialized(&name)?;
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
    anns: &[Annotation],
    types: &Types<'_>,
) -> Result<Vec<Stmt>, String> {
    types.push_scope();
    let result = (|| -> Result<Vec<Stmt>, String> {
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
        let mut body = lower_branch(statement.statement(), types)?;
        if !incrementor.is_empty() {
            if contains_continue_in_try(&body, 0) {
                return Err(
                    "continue inside a try statement in a for loop is not supported".to_owned()
                );
            }
            if contains_continue_in(&body, 0) {
                let mut declarations = BTreeSet::new();
                collect_ast_declarations(statement.statement(), &mut declarations);
                let mut targets = BTreeSet::new();
                collect_stmt_targets(&incrementor, &mut targets);
                if declarations.iter().any(|name| targets.contains(name)) {
                    return Err(
                        "classic for loops with continue and body declarations are not supported"
                            .to_owned(),
                    );
                }
            }
            rewrite_continue(&mut body, &incrementor, 0);
            body.extend(incrementor);
        }
        let annotations = lower_loop_annotations(anns, types)?;
        init.push(Stmt::While {
            cond,
            decreases: annotations.decreases.map(Box::new),
            span: types.span(node),
            invariant_spans: annotations.invariant_spans,
            invariant_clauses: annotations.invariant_clauses,
            decreases_span: annotations.decreases_span,
            first_var: None,
            body,
        });
        Ok(vec![Stmt::Block(init)])
    })();
    types.pop_scope();
    result
}

fn lower_for_of_statement(
    node: P<Node>,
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
    validate_user_identifier(&name)?;
    let (iterable, mut iterable_awaits) = skip_awaits(statement.expression());
    let mut elements = Vec::new();
    let mut element_type: Option<Type> = None;
    let mut variable_iterable: Option<String> = None;
    if matches!(iterable.kind(), Kind::ArrayLiteralExpression | Kind::CallExpression) {
        let yielded;
        let items = if iterable.kind() == Kind::CallExpression {
            let call = iterable.as_call_expression();
            let name = call.expression();
            if name.kind() != Kind::Identifier
                || types.is_bound(name.as_identifier().text())
                || !call.arguments().nodes().is_empty()
            {
                return Err("expected a local generator call".to_owned());
            }
            let generator = types.file.statements.nodes().iter().copied().find(|stmt| stmt.kind()==Kind::FunctionDeclaration &&
                stmt.as_function_declaration().asterisk_token().is_some() &&
                stmt.as_function_declaration().name().is_some_and(|id| id.as_identifier().text()==name.as_identifier().text()))
                .ok_or("for-of iterable must be an array literal, array variable or string variable or generator")?;
            if !is_await && generator.modifier_flags().contains(ModifierFlags::Async) {
                return Err("async generator requires for await".to_owned());
            }
            yielded = generator_values(generator, types.file)?;
            yielded.as_slice()
        } else {
            iterable.as_array_literal_expression().elements().nodes()
        };
        for element in items {
            let element = lower_expr(*element, types)?;
            let ty = match expr_type(&element, types) {
                Some(ty) => ty,
                None if matches!(element, Expr::Call { .. }) => Type::Number,
                None => {
                    return Err(
                        "for-of array elements must be numbers, booleans or strings".to_owned()
                    );
                }
            };
            if !matches!(ty, Type::Number | Type::Boolean | Type::String) {
                return Err("for-of array elements must be numbers, booleans or strings".to_owned());
            }
            if let Some(existing) = element_type {
                if existing != ty {
                    return Err(
                        "for-of array elements must be numbers, booleans or strings".to_owned()
                    );
                }
            } else {
                element_type = Some(ty);
            }
            elements.push(element);
        }
    } else if iterable.kind() == Kind::StringLiteral {
        let value =
            string_literal_value(iterable).ok_or_else(|| "invalid string literal".to_owned())?;
        for code_point in crate::js_string::code_point_strings(&value) {
            elements.push(Expr::String(code_point));
        }
        element_type = Some(Type::String);
    } else if iterable.kind() == Kind::Identifier {
        let iterable_name = iterable.as_identifier().text().to_owned();
        let ty = match types.lookup(&iterable_name) {
            Some(Type::NumberArray) => Type::Number,
            Some(Type::BooleanArray) => Type::Boolean,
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
    if declaration.type_().is_some() {
        return Err("for-of loop variable must not have a type annotation".to_owned());
    }
    types.push_scope();
    types.declare(&name, element_type);
    let user_body = lower_branch(statement.statement(), types);
    types.pop_scope();
    let user_body = user_body?;
    validate_restricted_calls(&user_body, types.functions, false)?;
    let offset = types.first_code_offset(node);
    let done_name = types.fresh(&format!("__tsrs_forof_done_{offset}"));
    let skip_name = types.fresh(&format!("__tsrs_forof_skip_{offset}"));
    let mut statements = vec![
        Stmt::Let { name: done_name.clone(), ty: None, value: Expr::Bool(BoolExpr::False) },
        Stmt::Let { name: skip_name.clone(), ty: None, value: Expr::Bool(BoolExpr::False) },
    ];
    // An explicitly awaited literal needs one await on the entire value,
    // even for an empty literal. Reuse variable iteration for this case.
    if variable_iterable.is_none() && iterable_awaits > 0 {
        let temp = types.fresh(&format!("__tsrs_forof_iterable_{offset}"));
        statements.push(Stmt::Let {
            name: temp.clone(),
            ty: None,
            value: lower_expr(statement.expression(), types)?,
        });
        variable_iterable = Some(temp);
        iterable_awaits = 0;
    }
    if let Some(iterable_name) = variable_iterable {
        if matches!(
            types.lookup(&iterable_name),
            Some(Type::NumberArray | Type::StringArray | Type::BooleanArray)
        ) && contains_assign_index(&user_body, &iterable_name)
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
        if contains_loop_control_in_try(&user_body, 0) {
            return Err("break or continue inside a try in a literal for-of loop is not supported"
                .to_owned());
        }
        // Array literals evaluate every element before the first iteration.
        // A break or return must not skip a later call's proof obligations.
        for (index, element) in elements.iter_mut().enumerate() {
            if !matches!(element, Expr::Num(NumExpr::Const(_)) | Expr::String(_)) {
                let temp = types.fresh(&format!("__tsrs_forof_value_{offset}_{index}"));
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

fn lower_for_in_statement(
    node: P<Node>,
    anns: &[Annotation],
    types: &Types<'_>,
) -> Result<Vec<Stmt>, String> {
    let statement = node.as_for_in_or_of_statement();
    if anns.iter().any(|annotation| {
        matches!(annotation.kind, AnnotationKind::Invariant | AnnotationKind::Decreases)
    }) {
        return Err("loop annotations on for-in are not supported".to_owned());
    }
    let initializer = statement.initializer();
    if initializer.kind() != Kind::VariableDeclarationList {
        return Err("for-in initializer must be a variable declaration".to_owned());
    }
    let list = initializer.as_variable_declaration_list();
    let declarations = list.declarations().nodes();
    if declarations.len() != 1 {
        return Err("for-in must declare exactly one variable".to_owned());
    }
    let declaration = declarations[0].as_variable_declaration();
    if declaration.initializer().is_some() {
        return Err("for-in loop variable must not have an initializer".to_owned());
    }
    if declaration.type_().is_some() {
        return Err("for-in loop variable must not have a type annotation".to_owned());
    }
    let name_node = declaration.name();
    if name_node.kind() != Kind::Identifier {
        return Err("for-in loop variable must be an identifier".to_owned());
    }
    let name = name_node.as_identifier().text().to_owned();
    validate_user_identifier(&name)?;
    let (iterable, awaits) = skip_awaits(statement.expression());
    if awaits > 0 {
        return Err("awaited for-in iterables are not supported".to_owned());
    }
    if iterable.kind() != Kind::Identifier {
        return Err("for-in iterable must be a local record variable".to_owned());
    }
    let record_name = iterable.as_identifier().text().to_owned();
    types.ensure_initialized(&record_name)?;
    let Some(keys) = types.record_keys(&record_name) else {
        return Err("for-in iterable must be a local record variable".to_owned());
    };
    let offset = types.first_code_offset(node);
    let keys_name = types.fresh(&format!("__tsrs_forin_keys_{offset}"));
    let mut statements = vec![Stmt::Let {
        name: keys_name.clone(),
        ty: Some(Type::StringArray),
        value: Expr::StringArray(keys.into_iter().map(StringExpr::Const).collect()),
    }];
    types.declare(&keys_name, Type::StringArray);
    types.push_scope();
    types.declare(&name, Type::String);
    let user_body = lower_branch(statement.statement(), types);
    types.pop_scope();
    let user_body = user_body?;
    validate_restricted_calls(&user_body, types.functions, false)?;
    let done_name = types.fresh(&format!("__tsrs_forin_done_{offset}"));
    let skip_name = types.fresh(&format!("__tsrs_forin_skip_{offset}"));
    statements.push(Stmt::Let {
        name: done_name.clone(),
        ty: None,
        value: Expr::Bool(BoolExpr::False),
    });
    statements.push(Stmt::Let {
        name: skip_name.clone(),
        ty: None,
        value: Expr::Bool(BoolExpr::False),
    });
    let body = rewrite_for_of_control(&user_body, &done_name, &skip_name, 0);
    statements.push(Stmt::ForOfVar {
        is_await: false,
        name,
        iterable: StaticOperand { value: keys_name, awaits: 0 },
        done: done_name,
        skip: skip_name,
        body,
    });
    Ok(statements)
}

fn contains_assign_index(stmts: &[Stmt], name: &str) -> bool {
    stmts.iter().any(|stmt| match stmt {
        Stmt::AssignIndex { name: target, .. }
        | Stmt::AssignDynamicIndex { name: target, .. }
        | Stmt::ArrayPush { name: target, .. }
        | Stmt::ArrayPop { name: target, .. } => target.value == name,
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
        Stmt::While {
            cond,
            decreases,
            span,
            invariant_spans,
            invariant_clauses,
            decreases_span,
            first_var,
            body,
        } => Stmt::While {
            cond: cond.clone(),
            decreases: decreases.clone(),
            span: *span,
            invariant_spans: invariant_spans.clone(),
            invariant_clauses: invariant_clauses.clone(),
            decreases_span: *decreases_span,
            first_var: first_var.clone(),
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
            try_block: try_block.clone(),
            catch_param: catch_param.clone(),
            catch_block: catch_block.clone(),
            finally_block: finally_block.clone(),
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
        // Transfer through `try`/`finally` is modeled with native `break` and
        // `continue`; only direct loop transfers use the generated flags.
        Stmt::Jump { .. }
        | Stmt::Try { .. }
        | Stmt::ArrayCopy { .. }
        | Stmt::ArrayPush { .. }
        | Stmt::ArrayPop { .. }
        | Stmt::Let { .. }
        | Stmt::Assign { .. }
        | Stmt::AssignIndex { .. }
        | Stmt::AssignDynamicIndex { .. }
        | Stmt::Return(..)
        | Stmt::Throw(_)
        | Stmt::Assert(..)
        | Stmt::Assume(..)
        | Stmt::Expr(_) => false,
    }
}

fn lower_do_statement(
    node: P<Node>,
    anns: &[Annotation],
    types: &Types<'_>,
) -> Result<Vec<Stmt>, String> {
    let statement = node.as_do_statement();
    let cond = lower_bool_expr(statement.expression(), types)?;
    let body = lower_branch(statement.statement(), types)?;
    let annotations = lower_loop_annotations(anns, types)?;
    let first_name = types.fresh(&format!("__tsrs_do_first_{}", types.first_code_offset(node)));
    let init = Stmt::Let { name: first_name.clone(), ty: None, value: Expr::Bool(BoolExpr::True) };
    let mut while_body =
        vec![Stmt::Assign { name: first_name.clone(), value: Expr::Bool(BoolExpr::False) }];
    while_body.extend(body);
    let while_stmt = Stmt::While {
        cond,
        decreases: annotations.decreases.map(Box::new),
        span: types.span(node),
        invariant_spans: annotations.invariant_spans,
        invariant_clauses: annotations.invariant_clauses,
        decreases_span: annotations.decreases_span,
        first_var: Some(first_name),
        body: while_body,
    };
    Ok(vec![Stmt::Block(vec![init, while_stmt])])
}

struct SwitchClause {
    condition: Option<BoolExpr>,
    body: Vec<Stmt>,
    terminates: bool,
}

fn lower_switch_statement(node: P<Node>, types: &Types<'_>) -> Result<Vec<Stmt>, String> {
    let statement = node.as_switch_statement();
    let switch_expr = lower_expr(statement.expression(), types)?;
    let switch_type = expr_type(&switch_expr, types);
    let case_block = statement.case_block().as_case_block();
    let clauses = case_block.clauses().nodes();
    if clauses.is_empty() {
        return Ok(vec![Stmt::Expr(switch_expr)]);
    }
    let temp_name = types.fresh(&format!("__tsrs_switch_{}", types.first_code_offset(node)));
    let temp_expr = Expr::Var(temp_name.clone());
    let switch_identifiers = collect_ast_identifiers(statement.expression());
    let mut clause_declarations = vec![BTreeSet::new(); clauses.len()];
    let mut clause_identifiers = vec![BTreeSet::new(); clauses.len()];
    let mut seen_declarations = BTreeSet::new();
    for (index, clause) in clauses.iter().enumerate() {
        let statements = match clause.kind() {
            Kind::CaseClause => clause.as_case_clause().statements().nodes(),
            Kind::DefaultClause => clause.as_default_clause().statements().nodes(),
            _ => continue,
        };
        for statement in statements {
            clause_identifiers[index].extend(collect_ast_identifiers(*statement));
            if statement.kind() == Kind::VariableStatement {
                let declaration_list = statement
                    .as_variable_statement()
                    .declaration_list()
                    .as_variable_declaration_list();
                for declaration in declaration_list.declarations().nodes() {
                    let name_node = declaration.as_variable_declaration().name();
                    if name_node.kind() != Kind::Identifier {
                        return Err(
                            "lexical declarations inside switch cases must use identifier names; wrap the case body in a block"
                                .to_owned(),
                        );
                    }
                    let name = name_node.as_identifier().text().to_owned();
                    if types.lookup(&name).is_some()
                        || !seen_declarations.insert(name.clone())
                        || !clause_declarations[index].insert(name)
                    {
                        return Err(
                            "lexical declarations inside switch cases cannot shadow outer or duplicate bindings; wrap the case body in a block"
                                .to_owned(),
                        );
                    }
                }
            }
        }
    }
    for (index, declarations) in clause_declarations.iter().enumerate() {
        if declarations.is_empty() {
            continue;
        }
        let referenced_outside = declarations.iter().any(|name| {
            switch_identifiers.contains(name)
                || clause_identifiers.iter().enumerate().any(|(other_index, identifiers)| {
                    other_index != index && identifiers.contains(name)
                })
        });
        if referenced_outside {
            return Err(
                "lexical declarations inside switch cases cannot be referenced from another clause or case expression; wrap the case body in a block"
                    .to_owned(),
            );
        }
    }
    types.push_scope();
    let mut parsed = Vec::new();
    let mut seen_default = false;
    for (clause_index, clause) in clauses.iter().enumerate() {
        match clause.kind() {
            Kind::CaseClause => {
                let case_clause = clause.as_case_clause();
                let case_expr = lower_expr(case_clause.expression(), types)?;
                let condition = compare_exprs(temp_expr.clone(), switch_type, case_expr, types)?;
                let statements = lower_statement_list(case_clause.statements().nodes(), types)?;
                let (body, terminates) = if statements.is_empty() {
                    (Vec::new(), false)
                } else {
                    finish_case_body(statements)?
                };
                if !clause_declarations[clause_index].is_empty() && !terminates {
                    return Err(
                        "lexical declarations inside switch cases must be in a terminating clause; wrap the case body in a block"
                            .to_owned(),
                    );
                }
                parsed.push(SwitchClause { condition: Some(condition), body, terminates });
            }
            Kind::DefaultClause => {
                if seen_default {
                    return Err("multiple default clauses are not supported".to_owned());
                }
                seen_default = true;
                let default_clause = clause.as_default_clause();
                let statements = lower_statement_list(default_clause.statements().nodes(), types)?;
                let (body, terminates) = if statements.is_empty() {
                    (Vec::new(), false)
                } else {
                    finish_case_body(statements)?
                };
                if !clause_declarations[clause_index].is_empty() && !terminates {
                    return Err(
                        "lexical declarations inside switch cases must be in a terminating clause; wrap the case body in a block"
                            .to_owned(),
                    );
                }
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
    types.pop_scope();
    Ok(vec![Stmt::Block(result)])
}

fn collect_ast_identifiers(node: P<Node>) -> BTreeSet<String> {
    fn visit(node: P<Node>, identifiers: &mut BTreeSet<String>) {
        if node.kind() == Kind::Identifier {
            identifiers.insert(node.as_identifier().text().to_owned());
        }
        node.for_each_child(&mut |child| {
            visit(child, identifiers);
            false
        });
    }
    let mut identifiers = BTreeSet::new();
    visit(node, &mut identifiers);
    identifiers
}

fn lower_statement_list(nodes: &[P<Node>], types: &Types<'_>) -> Result<Vec<Stmt>, String> {
    let mut statements = Vec::new();
    for statement in nodes {
        statements.extend(lower_stmt(*statement, types)?);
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
    if matches!(statements.last(), Some(Stmt::Return(..) | Stmt::Continue)) {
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
        Stmt::Try { try_block, catch_block, finally_block, .. } => {
            try_block.iter().any(contains_switch_break)
                || catch_block.as_ref().is_some_and(|block| block.iter().any(contains_switch_break))
                || finally_block.iter().any(contains_switch_break)
        }
        // A `break` inside a nested loop belongs to that loop, not the switch.
        _ => false,
    }
}

fn contains_continue_in_try(stmts: &[Stmt], loop_depth: usize) -> bool {
    stmts.iter().any(|stmt| match stmt {
        Stmt::Try { try_block, catch_block, finally_block, .. } => {
            contains_continue_at_depth(try_block, loop_depth)
                || catch_block
                    .as_ref()
                    .is_some_and(|block| contains_continue_at_depth(block, loop_depth))
                || contains_continue_at_depth(finally_block, loop_depth)
                || contains_continue_in_try(try_block, loop_depth)
                || catch_block
                    .as_ref()
                    .is_some_and(|block| contains_continue_in_try(block, loop_depth))
                || contains_continue_in_try(finally_block, loop_depth)
        }
        Stmt::If { then_branch, else_branch, .. } => {
            contains_continue_in_try(then_branch, loop_depth)
                || contains_continue_in_try(else_branch, loop_depth)
        }
        Stmt::Block(stmts) => contains_continue_in_try(stmts, loop_depth),
        Stmt::While { body, .. } | Stmt::ForOfVar { body, .. } => {
            contains_continue_in_try(body, loop_depth + 1)
        }
        _ => false,
    })
}

fn contains_continue_at_depth(stmts: &[Stmt], loop_depth: usize) -> bool {
    stmts.iter().any(|stmt| match stmt {
        Stmt::Jump { depth, breaking: false } => *depth == loop_depth,
        Stmt::Continue => loop_depth == 0,
        Stmt::If { then_branch, else_branch, .. } => {
            contains_continue_at_depth(then_branch, loop_depth)
                || contains_continue_at_depth(else_branch, loop_depth)
        }
        Stmt::Block(stmts) => contains_continue_at_depth(stmts, loop_depth),
        Stmt::Try { try_block, catch_block, finally_block, .. } => {
            contains_continue_at_depth(try_block, loop_depth)
                || catch_block
                    .as_ref()
                    .is_some_and(|block| contains_continue_at_depth(block, loop_depth))
                || contains_continue_at_depth(finally_block, loop_depth)
        }
        Stmt::While { body, .. } | Stmt::ForOfVar { body, .. } => {
            contains_continue_at_depth(body, loop_depth + 1)
        }
        _ => false,
    })
}

fn contains_loop_control_in_try(stmts: &[Stmt], loop_depth: usize) -> bool {
    stmts.iter().any(|stmt| match stmt {
        Stmt::Try { try_block, catch_block, finally_block, .. } => {
            contains_loop_control_at_depth(try_block, loop_depth)
                || catch_block
                    .as_ref()
                    .is_some_and(|block| contains_loop_control_at_depth(block, loop_depth))
                || contains_loop_control_at_depth(finally_block, loop_depth)
                || contains_loop_control_in_try(try_block, loop_depth)
                || catch_block
                    .as_ref()
                    .is_some_and(|block| contains_loop_control_in_try(block, loop_depth))
                || contains_loop_control_in_try(finally_block, loop_depth)
        }
        Stmt::If { then_branch, else_branch, .. } => {
            contains_loop_control_in_try(then_branch, loop_depth)
                || contains_loop_control_in_try(else_branch, loop_depth)
        }
        Stmt::Block(stmts) => contains_loop_control_in_try(stmts, loop_depth),
        Stmt::While { body, .. } | Stmt::ForOfVar { body, .. } => {
            contains_loop_control_in_try(body, loop_depth + 1)
        }
        _ => false,
    })
}

fn contains_loop_control_at_depth(stmts: &[Stmt], loop_depth: usize) -> bool {
    stmts.iter().any(|stmt| match stmt {
        Stmt::Break | Stmt::Continue => loop_depth == 0,
        Stmt::If { then_branch, else_branch, .. } => {
            contains_loop_control_at_depth(then_branch, loop_depth)
                || contains_loop_control_at_depth(else_branch, loop_depth)
        }
        Stmt::Block(stmts) => contains_loop_control_at_depth(stmts, loop_depth),
        Stmt::Try { try_block, catch_block, finally_block, .. } => {
            contains_loop_control_at_depth(try_block, loop_depth)
                || catch_block
                    .as_ref()
                    .is_some_and(|block| contains_loop_control_at_depth(block, loop_depth))
                || contains_loop_control_at_depth(finally_block, loop_depth)
        }
        Stmt::While { body, .. } | Stmt::ForOfVar { body, .. } => {
            contains_loop_control_at_depth(body, loop_depth + 1)
        }
        _ => false,
    })
}

fn is_user_call(name: &str, signatures: &BTreeMap<String, Signature>) -> bool {
    signatures.contains_key(name)
}

#[expect(dead_code, reason = "retained for structural call-dependency validation")]
fn user_call_in_bool(expression: &BoolExpr, signatures: &BTreeMap<String, Signature>) -> bool {
    match expression {
        BoolExpr::Await(value) | BoolExpr::Not(value) => user_call_in_bool(value, signatures),
        BoolExpr::DynamicIndex { index, .. } => user_call_in_num(index, signatures),
        BoolExpr::True | BoolExpr::False | BoolExpr::Var(_) | BoolExpr::ArrayIndex { .. } => false,
        BoolExpr::And(left, right)
        | BoolExpr::Or(left, right)
        | BoolExpr::Implies(left, right)
        | BoolExpr::Iff(left, right) => {
            user_call_in_bool(left, signatures) || user_call_in_bool(right, signatures)
        }
        BoolExpr::Compare(_, left, right) => {
            user_call_in_num(left, signatures) || user_call_in_num(right, signatures)
        }
        BoolExpr::StringEq { left, right } => {
            user_call_in_string(left, signatures) || user_call_in_string(right, signatures)
        }
        BoolExpr::StringMethod { object, args, .. } => {
            user_call_in_string(object, signatures)
                || args.iter().any(|argument| user_call_in_expr(argument, signatures))
        }
        BoolExpr::Call { name, args, .. } => {
            is_user_call(name, signatures)
                || args.iter().any(|argument| user_call_in_expr(argument, signatures))
        }
        BoolExpr::Ite { cond, then_value, else_value } => {
            user_call_in_bool(cond, signatures)
                || user_call_in_bool(then_value, signatures)
                || user_call_in_bool(else_value, signatures)
        }
    }
}

#[expect(dead_code, reason = "retained for structural call-dependency validation")]
fn user_call_in_num(expression: &NumExpr, signatures: &BTreeMap<String, Signature>) -> bool {
    match expression {
        NumExpr::Await(value) | NumExpr::Neg(value) => user_call_in_num(value, signatures),
        NumExpr::DynamicIndex { index, .. } => user_call_in_num(index, signatures),
        NumExpr::Decimal(_)
        | NumExpr::Const(_)
        | NumExpr::Var(_)
        | NumExpr::Index { .. }
        | NumExpr::Length { .. } => false,
        NumExpr::Add(left, right)
        | NumExpr::Sub(left, right)
        | NumExpr::Mul(left, right)
        | NumExpr::Div { left, right, .. } => {
            user_call_in_num(left, signatures) || user_call_in_num(right, signatures)
        }
        NumExpr::Call { name, args, .. } => {
            is_user_call(name, signatures)
                || args.iter().any(|argument| user_call_in_expr(argument, signatures))
        }
        NumExpr::StringLength(value) => user_call_in_string(value, signatures),
        NumExpr::StringMethod { object, args, .. } => {
            user_call_in_string(object, signatures)
                || args.iter().any(|argument| user_call_in_expr(argument, signatures))
        }
        NumExpr::Ite { cond, then_value, else_value } => {
            user_call_in_bool(cond, signatures)
                || user_call_in_num(then_value, signatures)
                || user_call_in_num(else_value, signatures)
        }
    }
}

#[expect(dead_code, reason = "retained for structural call-dependency validation")]
fn user_call_in_string(expression: &StringExpr, signatures: &BTreeMap<String, Signature>) -> bool {
    match expression {
        StringExpr::Await(value) => user_call_in_string(value, signatures),
        StringExpr::Const(_) | StringExpr::Var(_) | StringExpr::Index { .. } => false,
        StringExpr::Concat(left, right) => {
            user_call_in_string(left, signatures) || user_call_in_string(right, signatures)
        }
        StringExpr::ArrayIndex { array, .. } => user_call_in_string(array, signatures),
        StringExpr::Method { object, args, .. } => {
            user_call_in_string(object, signatures)
                || args.iter().any(|argument| user_call_in_expr(argument, signatures))
        }
    }
}

#[expect(dead_code, reason = "retained for structural call-dependency validation")]
fn user_call_in_expr(expression: &Expr, signatures: &BTreeMap<String, Signature>) -> bool {
    match expression {
        Expr::Await(value) => user_call_in_expr(value, signatures),
        Expr::Var(_)
        | Expr::String(_)
        | Expr::Index { .. }
        | Expr::Error(_)
        | Expr::Field { .. } => false,
        Expr::Num(value) => user_call_in_num(value, signatures),
        Expr::Bool(value) => user_call_in_bool(value, signatures),
        Expr::Call { name, args, .. } => {
            is_user_call(name, signatures)
                || args.iter().any(|argument| user_call_in_expr(argument, signatures))
        }
        Expr::Array(elements) => {
            elements.iter().any(|element| user_call_in_expr(element, signatures))
        }
        Expr::BoolArray(elements) => {
            elements.iter().any(|element| user_call_in_expr(element, signatures))
        }
        Expr::Record(fields) => {
            fields.iter().any(|(_, value)| user_call_in_expr(value, signatures))
        }
        Expr::StringArray(elements) => {
            elements.iter().any(|element| user_call_in_string(element, signatures))
        }
        Expr::StringConcat { left, right } => {
            user_call_in_string(left, signatures) || user_call_in_string(right, signatures)
        }
        Expr::StringSplit { object, separator, limit } => {
            user_call_in_string(object, signatures)
                || user_call_in_string(separator, signatures)
                || limit.as_ref().is_some_and(|limit| user_call_in_num(limit, signatures))
        }
        Expr::StringArrayIndex { array, .. } => user_call_in_expr(array, signatures),
        Expr::StringValue(value) | Expr::DynamicError(value) => {
            user_call_in_string(value, signatures)
        }
    }
}

fn validate_restricted_call_expr(
    expression: &Expr,
    signatures: &BTreeMap<String, Signature>,
    in_try: bool,
) -> Result<(), String> {
    match expression {
        Expr::Await(value) => validate_restricted_call_expr(value, signatures, in_try),
        Expr::Var(_)
        | Expr::String(_)
        | Expr::Index { .. }
        | Expr::Error(_)
        | Expr::Field { .. } => Ok(()),
        Expr::Num(value) => validate_restricted_call_num(value, signatures, in_try),
        Expr::Bool(value) => validate_restricted_call_bool(value, signatures, in_try),
        Expr::Call { name, args, .. } => {
            if in_try
                && is_user_call(name, signatures)
                && !signatures.get(name).is_some_and(|sig| sig.has_exception_contract)
            {
                return Err(format!(
                    "call to {name} inside a try statement may throw and is not supported; inline the call or move it outside try"
                ));
            }
            for argument in args {
                validate_restricted_call_expr(argument, signatures, in_try)?;
            }
            Ok(())
        }
        Expr::Array(elements) | Expr::BoolArray(elements) => {
            for element in elements {
                validate_restricted_call_expr(element, signatures, in_try)?;
            }
            Ok(())
        }
        Expr::Record(fields) => {
            for (_, value) in fields {
                validate_restricted_call_expr(value, signatures, in_try)?;
            }
            Ok(())
        }
        Expr::StringArray(elements) => {
            for element in elements {
                validate_restricted_call_string(element, signatures, in_try)?;
            }
            Ok(())
        }
        Expr::StringConcat { left, right } => {
            validate_restricted_call_string(left, signatures, in_try)?;
            validate_restricted_call_string(right, signatures, in_try)
        }
        Expr::StringSplit { object, separator, limit } => {
            validate_restricted_call_string(object, signatures, in_try)?;
            validate_restricted_call_string(separator, signatures, in_try)?;
            if let Some(limit) = limit {
                validate_restricted_call_num(limit, signatures, in_try)?;
            }
            Ok(())
        }
        Expr::StringArrayIndex { array, .. } => {
            validate_restricted_call_expr(array, signatures, in_try)
        }
        Expr::StringValue(value) | Expr::DynamicError(value) => {
            validate_restricted_call_string(value, signatures, in_try)
        }
    }
}

fn validate_restricted_call_num(
    expression: &NumExpr,
    signatures: &BTreeMap<String, Signature>,
    in_try: bool,
) -> Result<(), String> {
    match expression {
        NumExpr::Await(value) | NumExpr::Neg(value) => {
            validate_restricted_call_num(value, signatures, in_try)
        }
        NumExpr::DynamicIndex { index, .. } => {
            validate_restricted_call_num(index, signatures, in_try)
        }
        NumExpr::Decimal(_)
        | NumExpr::Const(_)
        | NumExpr::Var(_)
        | NumExpr::Index { .. }
        | NumExpr::Length { .. } => Ok(()),
        NumExpr::Add(left, right)
        | NumExpr::Sub(left, right)
        | NumExpr::Mul(left, right)
        | NumExpr::Div { left, right, .. } => {
            validate_restricted_call_num(left, signatures, in_try)?;
            validate_restricted_call_num(right, signatures, in_try)
        }
        NumExpr::Call { name, args, .. } => {
            if in_try
                && is_user_call(name, signatures)
                && !signatures.get(name).is_some_and(|sig| sig.has_exception_contract)
            {
                return Err(format!(
                    "call to {name} inside a try statement may throw and is not supported; inline the call or move it outside try"
                ));
            }
            for argument in args {
                validate_restricted_call_expr(argument, signatures, in_try)?;
            }
            Ok(())
        }
        NumExpr::StringLength(value) => validate_restricted_call_string(value, signatures, in_try),
        NumExpr::StringMethod { object, args, .. } => {
            validate_restricted_call_string(object, signatures, in_try)?;
            for argument in args {
                validate_restricted_call_expr(argument, signatures, in_try)?;
            }
            Ok(())
        }
        NumExpr::Ite { cond, then_value, else_value } => {
            validate_restricted_call_bool(cond, signatures, in_try)?;
            validate_restricted_call_num(then_value, signatures, in_try)?;
            validate_restricted_call_num(else_value, signatures, in_try)
        }
    }
}

fn validate_restricted_call_bool(
    expression: &BoolExpr,
    signatures: &BTreeMap<String, Signature>,
    in_try: bool,
) -> Result<(), String> {
    match expression {
        BoolExpr::Await(value) | BoolExpr::Not(value) => {
            validate_restricted_call_bool(value, signatures, in_try)
        }
        BoolExpr::DynamicIndex { index, .. } => {
            validate_restricted_call_num(index, signatures, in_try)
        }
        BoolExpr::True | BoolExpr::False | BoolExpr::Var(_) | BoolExpr::ArrayIndex { .. } => Ok(()),
        BoolExpr::And(left, right)
        | BoolExpr::Or(left, right)
        | BoolExpr::Implies(left, right)
        | BoolExpr::Iff(left, right) => {
            validate_restricted_call_bool(left, signatures, in_try)?;
            validate_restricted_call_bool(right, signatures, in_try)
        }
        BoolExpr::Compare(_, left, right) => {
            validate_restricted_call_num(left, signatures, in_try)?;
            validate_restricted_call_num(right, signatures, in_try)
        }
        BoolExpr::StringEq { left, right } => {
            validate_restricted_call_string(left, signatures, in_try)?;
            validate_restricted_call_string(right, signatures, in_try)
        }
        BoolExpr::StringMethod { object, args, .. } => {
            validate_restricted_call_string(object, signatures, in_try)?;
            for argument in args {
                validate_restricted_call_expr(argument, signatures, in_try)?;
            }
            Ok(())
        }
        BoolExpr::Call { name, args, .. } => {
            if in_try
                && is_user_call(name, signatures)
                && !signatures.get(name).is_some_and(|sig| sig.has_exception_contract)
            {
                return Err(format!(
                    "call to {name} inside a try statement may throw and is not supported; inline the call or move it outside try"
                ));
            }
            for argument in args {
                validate_restricted_call_expr(argument, signatures, in_try)?;
            }
            Ok(())
        }
        BoolExpr::Ite { cond, then_value, else_value } => {
            validate_restricted_call_bool(cond, signatures, in_try)?;
            validate_restricted_call_bool(then_value, signatures, in_try)?;
            validate_restricted_call_bool(else_value, signatures, in_try)
        }
    }
}

fn validate_restricted_call_string(
    expression: &StringExpr,
    signatures: &BTreeMap<String, Signature>,
    in_try: bool,
) -> Result<(), String> {
    match expression {
        StringExpr::Await(value) => validate_restricted_call_string(value, signatures, in_try),
        StringExpr::Const(_) | StringExpr::Var(_) | StringExpr::Index { .. } => Ok(()),
        StringExpr::Concat(left, right) => {
            validate_restricted_call_string(left, signatures, in_try)?;
            validate_restricted_call_string(right, signatures, in_try)
        }
        StringExpr::ArrayIndex { array, .. } => {
            validate_restricted_call_string(array, signatures, in_try)
        }
        StringExpr::Method { object, args, .. } => {
            validate_restricted_call_string(object, signatures, in_try)?;
            for argument in args {
                validate_restricted_call_expr(argument, signatures, in_try)?;
            }
            Ok(())
        }
    }
}

fn validate_restricted_calls_stmt(
    statement: &Stmt,
    signatures: &BTreeMap<String, Signature>,
    in_try: bool,
) -> Result<(), String> {
    match statement {
        Stmt::Let { value, .. } | Stmt::Assign { value, .. } | Stmt::AssignIndex { value, .. } => {
            validate_restricted_call_expr(value, signatures, in_try)
        }
        Stmt::AssignDynamicIndex { index, value, .. } => {
            validate_restricted_call_num(index, signatures, in_try)?;
            validate_restricted_call_expr(value, signatures, in_try)
        }
        Stmt::ArrayPush { value, .. } => validate_restricted_call_expr(value, signatures, in_try),
        Stmt::If { cond, then_branch, else_branch } => {
            validate_restricted_call_bool(cond, signatures, in_try)?;
            validate_restricted_calls(then_branch, signatures, in_try)?;
            validate_restricted_calls(else_branch, signatures, in_try)
        }
        Stmt::While { cond, decreases, invariant_clauses, body, .. } => {
            validate_restricted_call_bool(cond, signatures, in_try)?;
            for (invariant, _) in invariant_clauses {
                validate_restricted_call_bool(invariant, signatures, in_try)?;
            }
            if let Some(decreases) = decreases {
                validate_restricted_call_num(decreases, signatures, in_try)?;
            }
            validate_restricted_calls(body, signatures, in_try)
        }
        Stmt::ForOfVar { body, .. } => validate_restricted_calls(body, signatures, in_try),
        Stmt::Try { try_block, catch_block, finally_block, .. } => {
            validate_restricted_calls(try_block, signatures, true)?;
            if let Some(catch_block) = catch_block {
                validate_restricted_calls(catch_block, signatures, true)?;
            }
            validate_restricted_calls(finally_block, signatures, true)
        }
        Stmt::Block(statements) => validate_restricted_calls(statements, signatures, in_try),
        Stmt::Return(Some(expression), _) | Stmt::Expr(expression) | Stmt::Throw(expression) => {
            validate_restricted_call_expr(expression, signatures, in_try)
        }
        Stmt::Assert(formula, _) | Stmt::Assume(formula, _) => {
            validate_restricted_call_bool(formula, signatures, in_try)
        }
        Stmt::ArrayCopy { .. }
        | Stmt::ArrayPop { .. }
        | Stmt::Return(None, _)
        | Stmt::Jump { .. }
        | Stmt::Break
        | Stmt::Continue => Ok(()),
    }
}

fn validate_restricted_calls(
    statements: &[Stmt],
    signatures: &BTreeMap<String, Signature>,
    in_try: bool,
) -> Result<(), String> {
    for statement in statements {
        validate_restricted_calls_stmt(statement, signatures, in_try)?;
    }
    Ok(())
}

struct LoopAnnotations {
    decreases: Option<NumExpr>,
    invariant_spans: Vec<SourceSpan>,
    invariant_clauses: Vec<(BoolExpr, SourceSpan)>,
    decreases_span: Option<SourceSpan>,
}

fn lower_loop_annotations(
    anns: &[Annotation],
    types: &Types<'_>,
) -> Result<LoopAnnotations, String> {
    let mut decreases = None;
    let mut invariant_spans = Vec::new();
    let mut invariant_clauses = Vec::new();
    let mut decreases_span = None;
    for annotation in anns {
        match annotation.kind {
            AnnotationKind::Invariant => {
                let formula = attach_bool_formula(
                    heap::loop_formula(&annotation.text, types)?,
                    types.file,
                    annotation,
                );
                let formula = formula.subst(&ghost_bindings(types), &BTreeMap::new());
                ensure_bool_initialized(&formula, types)?;
                let formula = normalize_boolean_equalities(formula, &|name| types.lookup(name));
                invariant_clauses.push((formula, annotation.span));
                invariant_spans.push(annotation.span);
            }
            AnnotationKind::Decreases => {
                if decreases.is_some() {
                    return Err("multiple @decreases annotations on a loop".to_owned());
                }
                let formula = attach_num_formula(
                    parse_num(&annotation.text)?.subst(&ghost_bindings(types)),
                    types.file,
                    annotation,
                );
                ensure_num_initialized(&formula, types)?;
                decreases = Some(formula);
                decreases_span = Some(annotation.span);
            }
            _ => {}
        }
    }
    if let Some(span) = invariant_spans.first().copied() {
        for fact in heap::invariants(types) {
            invariant_clauses.insert(0, (fact, span));
            invariant_spans.insert(0, span);
        }
    }
    Ok(LoopAnnotations { decreases, invariant_spans, invariant_clauses, decreases_span })
}

fn rewrite_continue(stmts: &mut [Stmt], incrementor: &[Stmt], loop_depth: usize) {
    for stmt in stmts {
        match stmt {
            Stmt::Jump { depth, breaking: false } if *depth == loop_depth => {
                let mut replacement = incrementor.to_vec();
                replacement.push(stmt.clone());
                *stmt = Stmt::Block(replacement);
            }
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

fn contains_continue_in(stmts: &[Stmt], loop_depth: usize) -> bool {
    stmts.iter().any(|statement| match statement {
        Stmt::Jump { depth, breaking: false } => *depth == loop_depth,
        Stmt::Continue => loop_depth == 0,
        Stmt::While { body, .. } => contains_continue_in(body, loop_depth + 1),
        Stmt::If { then_branch, else_branch, .. } => {
            contains_continue_in(then_branch, loop_depth)
                || contains_continue_in(else_branch, loop_depth)
        }
        Stmt::Block(body) => contains_continue_in(body, loop_depth),
        Stmt::Try { try_block, catch_block, finally_block, .. } => {
            contains_continue_in(try_block, loop_depth)
                || catch_block.as_deref().is_some_and(|body| contains_continue_in(body, loop_depth))
                || contains_continue_in(finally_block, loop_depth)
        }
        _ => false,
    })
}

fn collect_ast_declarations(node: P<Node>, declarations: &mut BTreeSet<String>) {
    if node.kind() == Kind::VariableDeclaration {
        let name = node.as_variable_declaration().name();
        if name.kind() == Kind::Identifier {
            declarations.insert(name.as_identifier().text().to_owned());
        }
    }
    node.for_each_child(&mut |child| {
        collect_ast_declarations(child, declarations);
        false
    });
}

fn collect_stmt_targets(stmts: &[Stmt], targets: &mut BTreeSet<String>) {
    for statement in stmts {
        match statement {
            Stmt::Assign { name, .. } => {
                targets.insert(name.clone());
            }
            Stmt::AssignIndex { name, .. } | Stmt::AssignDynamicIndex { name, .. } => {
                targets.insert(name.value.clone());
            }
            Stmt::ArrayCopy { destination, .. } => {
                targets.insert(destination.clone());
            }
            Stmt::ArrayPush { name, destination, .. }
            | Stmt::ArrayPop { name, destination, .. } => {
                targets.insert(name.value.clone());
                if let Some(destination) = destination {
                    targets.insert(destination.clone());
                }
            }
            Stmt::While { body, .. } | Stmt::ForOfVar { body, .. } => {
                collect_stmt_targets(body, targets);
            }
            Stmt::If { then_branch, else_branch, .. } => {
                collect_stmt_targets(then_branch, targets);
                collect_stmt_targets(else_branch, targets);
            }
            Stmt::Block(statements) => collect_stmt_targets(statements, targets),
            Stmt::Try { try_block, catch_block, finally_block, .. } => {
                collect_stmt_targets(try_block, targets);
                if let Some(block) = catch_block {
                    collect_stmt_targets(block, targets);
                }
                collect_stmt_targets(finally_block, targets);
            }
            Stmt::Let { .. }
            | Stmt::Return(..)
            | Stmt::Throw(_)
            | Stmt::Assert(..)
            | Stmt::Assume(..)
            | Stmt::Expr(_)
            | Stmt::Jump { .. }
            | Stmt::Break
            | Stmt::Continue => {}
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

fn is_boolean_array_literal(elements: &[P<Node>], types: &Types<'_>) -> bool {
    !elements.is_empty()
        && elements.iter().all(|element| {
            node_type(*element, types).or_else(|| infer_expr_type(*element, types))
                == Some(Type::Boolean)
        })
}

fn lower_conditional_expr(node: P<Node>, types: &Types<'_>) -> Result<Expr, String> {
    let conditional = node.as_conditional_expression();
    let cond = lower_bool_expr(conditional.condition(), types)?;
    let then_value = lower_expr(conditional.when_true(), types)?;
    let else_value = lower_expr(conditional.when_false(), types)?;
    let then_type = expr_type(&then_value, types);
    let else_type = expr_type(&else_value, types);
    let ty = match (then_type, else_type) {
        (Some(left), Some(right)) if left == right => left,
        _ => {
            return Err("conditional expression branches must have matching known types".to_owned());
        }
    };
    match ty {
        Type::Number => Ok(Expr::Num(NumExpr::Ite {
            cond: Box::new(cond),
            then_value: Box::new(expr_to_num(then_value)?),
            else_value: Box::new(expr_to_num(else_value)?),
        })),
        Type::Boolean => Ok(Expr::Bool(BoolExpr::Ite {
            cond: Box::new(cond),
            then_value: Box::new(expr_to_bool(then_value)?),
            else_value: Box::new(expr_to_bool(else_value)?),
        })),
        Type::String => {
            Err("conditional expressions with string branches are not supported".to_owned())
        }
        other => Err(format!("conditional expression with {other:?} branches is not supported")),
    }
}

// Closed floating-point computations are folded only at an explicit conversion
// or a predicate boundary. NaN, infinities and -0 never enter the integer IR.
fn builtin(name: &str, types: &Types<'_>) -> bool {
    !types.is_bound(name)
        && !types.functions.contains_key(name)
        && !types.call_aliases.contains_key(name)
        && !types.namespaces.contains_key(name)
        && !types.file.statements.nodes().iter().any(|stmt| {
            matches!(
                stmt.kind(),
                Kind::ClassDeclaration | Kind::EnumDeclaration | Kind::FunctionDeclaration
            ) && stmt.name().is_some_and(|id| {
                id.kind() == Kind::Identifier && id.as_identifier().text() == name
            })
        })
}

fn closed_number(node: P<Node>, types: &Types<'_>, coerce: bool) -> Option<f64> {
    match node.kind() {
        Kind::ParenthesizedExpression => {
            closed_number(node.as_parenthesized_expression().expression(), types, coerce)
        }
        Kind::NumericLiteral => node.as_numeric_literal().text().parse().ok(),
        Kind::Identifier => {
            let name = node.as_identifier().text();
            if !builtin(name, types) {
                return None;
            }
            match name {
                "NaN" => Some(f64::NAN),
                "Infinity" => Some(f64::INFINITY),
                _ => None,
            }
        }
        Kind::PrefixUnaryExpression => {
            let unary = node.as_prefix_unary_expression();
            match unary.operator() {
                Kind::MinusToken => Some(-closed_number(unary.operand(), types, true)?),
                Kind::PlusToken => closed_number(unary.operand(), types, true),
                _ => None,
            }
        }
        Kind::BinaryExpression => {
            let binary = node.as_binary_expression();
            let a = closed_number(binary.left(), types, false)?;
            let b = closed_number(binary.right(), types, false)?;
            match binary.operator_token().kind() {
                Kind::PlusToken => Some(a + b),
                Kind::MinusToken => Some(a - b),
                Kind::AsteriskToken => Some(a * b),
                Kind::SlashToken => Some(a / b),
                Kind::PercentToken => Some(a % b),
                _ => None,
            }
        }
        Kind::CallExpression => {
            let call = node.as_call_expression();
            let callee = call.expression();
            if callee.kind() != Kind::Identifier
                || callee.as_identifier().text() != "Number"
                || !builtin("Number", types)
            {
                return None;
            }
            match call.arguments().nodes() {
                [] => Some(0.0),
                [arg] => closed_number(*arg, types, true),
                _ => None,
            }
        }
        Kind::StringLiteral if coerce => {
            let value = string_literal_value(node)?;
            let text = value.trim_matches([' ', '\t', '\n', '\r']);
            match text {
                "" => Some(0.0),
                "Infinity" | "+Infinity" => Some(f64::INFINITY),
                "-Infinity" => Some(f64::NEG_INFINITY),
                "NaN" => Some(f64::NAN),
                _ if text.bytes().all(|c| c.is_ascii_digit() || b"+-.Ee".contains(&c)) => {
                    Some(text.parse().unwrap_or(f64::NAN))
                }
                _ => None,
            }
        }
        Kind::TrueKeyword if coerce => Some(1.0),
        Kind::FalseKeyword | Kind::NullKeyword if coerce => Some(0.0),
        _ => None,
    }
}

fn numeric_builtin(node: P<Node>, types: &Types<'_>) -> Option<Expr> {
    let call = node.as_call_expression();
    let callee = call.expression();
    if callee.kind() == Kind::Identifier {
        let n = closed_number(node, types, false)?;
        if !n.is_finite()
            || n.fract() != 0.0
            || n.abs() > 9_007_199_254_740_991.0
            || n.to_bits() == (-0.0_f64).to_bits()
        {
            return None;
        }
        return Some(Expr::Num(NumExpr::Const(format!("{n:.0}").parse().ok()?)));
    }
    if callee.kind() != Kind::PropertyAccessExpression {
        return None;
    }
    let access = callee.as_property_access_expression();
    if access.expression().kind() != Kind::Identifier
        || access.name().kind() != Kind::Identifier
        || access.question_dot_token().is_some()
    {
        return None;
    }
    let name = access.expression().as_identifier().text();
    if !matches!(name, "Object" | "Number") || !builtin(name, types) {
        return None;
    }
    let value = match (name, access.name().as_identifier().text(), call.arguments().nodes()) {
        ("Number", "isNaN", [arg]) => closed_number(*arg, types, false)?.is_nan(),
        ("Number", "isFinite", [arg]) => closed_number(*arg, types, false)?.is_finite(),
        ("Number", "isInteger", [arg]) => closed_number(*arg, types, false)?.fract() == 0.0,
        ("Object", "is", [a, b]) => {
            let a = closed_number(*a, types, false)?;
            let b = closed_number(*b, types, false)?;
            a.to_bits() == b.to_bits() || (a.is_nan() && b.is_nan())
        }
        _ => return None,
    };
    Some(Expr::Bool(if value { BoolExpr::True } else { BoolExpr::False }))
}

fn lower_expr(node: P<Node>, types: &Types<'_>) -> Result<Expr, String> {
    if node.kind() == Kind::AwaitExpression
        && let Some((rejected, value)) = protocol::awaited(node, types)?
    {
        if rejected {
            return Err("nested rejection requires a separate await statement".to_owned());
        }
        return Ok(value);
    }
    if let Some(value) = protocol::property(node, types) {
        return Ok(value);
    }
    if types.heap.borrow().is_some()
        && let Some((ty, value)) = heap::read(node, types)?
    {
        if ty == Type::Record {
            return Err("heap addresses cannot escape as scalar values".to_owned());
        }
        return Ok(value);
    }
    match node.kind() {
        Kind::AwaitExpression => {
            Ok(Expr::Await(Box::new(lower_expr(node.as_await_expression().expression(), types)?)))
        }
        Kind::NumericLiteral => {
            let text = node.as_numeric_literal().text();
            if types.arithmetic != crate::ir::Arithmetic::Kernel && text.contains(['.', 'e', 'E']) {
                return Ok(Expr::Num(NumExpr::Decimal(text.to_owned())));
            }
            let value =
                text.parse::<i128>().map_err(|_| format!("invalid numeric literal {text}"))?;
            Ok(Expr::Num(NumExpr::Const(value)))
        }
        Kind::StringLiteral => Ok(Expr::String(
            string_literal_value(node).ok_or_else(|| "invalid string literal".to_owned())?,
        )),
        Kind::Identifier => {
            let name = node.as_identifier().text();
            types.ensure_initialized(name)?;
            if types.lookup(name) == Some(Type::Record) {
                if types.is_tuple(name) {
                    return Err(format!(
                        "tuple variable {name} cannot be used as a value; access its elements"
                    ));
                }
                return Err(format!(
                    "record variable {name} cannot be used as a value; access its fields"
                ));
            }
            Ok(Expr::Var(name.to_owned()))
        }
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
                Kind::PlusToken => {
                    if node_type(operand, types) != Some(Type::Number) {
                        return Err("unary plus is only supported on numbers".to_owned());
                    }
                    lower_expr(operand, types)
                }
                Kind::ExclamationToken => {
                    Ok(Expr::Bool(BoolExpr::not(lower_bool_expr(operand, types)?)))
                }
                other => Err(format!("unsupported unary operator {other:?}")),
            }
        }
        Kind::BinaryExpression => lower_binary(node, types),
        Kind::CallExpression => {
            if let Some(value) = numeric_builtin(node, types) {
                return Ok(value);
            }
            let call = node.as_call_expression();
            let callee = call.expression();
            if callee.kind() == Kind::PropertyAccessExpression {
                let access = callee.as_property_access_expression();
                if access.question_dot_token().is_some() {
                    return Err("optional chaining is not supported".to_owned());
                }
                let object = access.expression();
                let property = access.name();
                if object.kind() == Kind::Identifier && property.kind() == Kind::Identifier {
                    let object_name = object.as_identifier().text();
                    let method = property.as_identifier().text();
                    let args = call.arguments().nodes();
                    if types.arithmetic == crate::ir::Arithmetic::Ieee754
                        && builtin(object_name, types)
                        && matches!(
                            (object_name, method),
                            ("Number", "isNaN" | "isFinite") | ("Object", "is")
                        )
                    {
                        let args = args
                            .iter()
                            .map(|arg| lower_num_expr(*arg, types).map(Expr::Num))
                            .collect::<Result<Vec<_>, _>>()?;
                        return Ok(Expr::Bool(BoolExpr::Call {
                            name: format!("{object_name}.{method}"),
                            args,
                            span: types.span(node),
                        }));
                    }
                    if object_name == "Promise"
                        && method == "resolve"
                        && builtin(object_name, types)
                        && args.len() == 1
                    {
                        if node.parent().is_none_or(|parent| parent.kind() != Kind::AwaitExpression)
                        {
                            return Err("Promise.resolve requires direct await".to_owned());
                        }
                        return lower_expr(args[0], types);
                    }
                    if types.is_map(object_name) && matches!(method, "get" | "has") {
                        if args.len() != 1 {
                            return Err(format!(
                                "Map method {method} expects exactly one argument"
                            ));
                        }
                        let Some(key) = scalar_literal_key(args[0], types)? else {
                            return Err("Map lookups require a scalar literal key".to_owned());
                        };
                        types.ensure_initialized(object_name)?;
                        if method == "has" {
                            let present = types.map_has_key(object_name, &key).unwrap_or(false);
                            return Ok(Expr::Bool(if present {
                                BoolExpr::True
                            } else {
                                BoolExpr::False
                            }));
                        }
                        let Some((temp, ty)) = types.map_entry(object_name, &key) else {
                            return Err(format!("Map key {key} is not known for {object_name}"));
                        };
                        return match ty {
                            Type::Number => Ok(Expr::Num(NumExpr::Var(temp))),
                            Type::Boolean => Ok(Expr::Bool(BoolExpr::Var(temp))),
                            Type::String => Ok(Expr::Var(temp)),
                            other => Err(format!("Map values of type {other:?} are unsupported")),
                        };
                    }
                    if types.is_set(object_name) && method == "has" {
                        if args.len() != 1 {
                            return Err("Set has expects exactly one argument".to_owned());
                        }
                        let Some(key) = scalar_literal_key(args[0], types)? else {
                            return Err(
                                "Set membership tests require a scalar literal element".to_owned()
                            );
                        };
                        types.ensure_initialized(object_name)?;
                        let present = types.set_has_key(object_name, &key).unwrap_or(false);
                        return Ok(Expr::Bool(if present {
                            BoolExpr::True
                        } else {
                            BoolExpr::False
                        }));
                    }
                }
            }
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
                            if args.is_empty() || args.len() > 2 {
                                return Err(
                                    "string method split expects 1 to 2 arguments".to_owned()
                                );
                            }
                            let separator = expr_to_string_expr(&args[0]).ok_or_else(|| {
                                "string method split expects a string argument".to_owned()
                            })?;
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
            if callee.kind() == Kind::PropertyAccessExpression {
                let access = callee.as_property_access_expression();
                if access.expression().kind() == Kind::Identifier
                    && access.name().kind() == Kind::Identifier
                    && access.name().as_identifier().text() == "split"
                    && call.arguments().nodes().is_empty()
                {
                    return Err("string method split expects 1 to 2 arguments".to_owned());
                }
            }
            let name = lower_call_name(callee, types)?;
            let mut args = Vec::new();
            for argument in call.arguments().nodes() {
                args.push(lower_expr(*argument, types)?);
            }
            let span = types.span(node);
            Ok(Expr::Call { name, args, span })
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
            if is_boolean_array_literal(nodes, types) {
                let mut elements = Vec::new();
                for element in nodes {
                    let boolean = lower_bool_expr(*element, types)?;
                    elements.push(Expr::Bool(boolean));
                }
                return Ok(Expr::BoolArray(elements));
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
            let argument = access.argument_expression();
            if let Some(name) = local_operand(array)
                && types.is_tuple(&name.value)
            {
                if name.awaits > 0 || skip_awaits(argument).1 > 0 {
                    return Err("awaited tuple indexing is not supported".to_owned());
                }
                let index = array_index(argument)?;
                let bindings = types
                    .tuple_bindings(&name.value)
                    .ok_or_else(|| format!("tuple {} has no element layout", name.value))?;
                let Some((temp, ty)) = bindings.get(index.value) else {
                    return Err(format!(
                        "tuple index {} out of bounds for {} (length {})",
                        index.value,
                        name.value,
                        bindings.len()
                    ));
                };
                return scalar_field_value(temp, *ty);
            }
            if array.kind() == Kind::StringLiteral {
                let index = array_index(argument)?;
                if index.awaits > 0 {
                    return Err("awaited string literal indexing is not supported".to_owned());
                }
                let value = string_literal_value(array)
                    .ok_or_else(|| "invalid string literal".to_owned())?;
                let Some(indexed) = crate::js_string::code_unit_string(&value, index.value) else {
                    return Err(format!(
                        "string literal index {} out of bounds (UTF-16 length {})",
                        index.value,
                        crate::js_string::utf16_length(&value)
                    ));
                };
                return Ok(Expr::String(indexed));
            }
            if let Some(name) = local_operand(array) {
                let array_type = types.lookup(&name.value);
                if matches!(array_type, Some(Type::NumberArray | Type::BooleanArray)) {
                    let Some(index) = try_array_index_literal(argument)? else {
                        if name.awaits > 0 || skip_awaits(argument).1 > 0 {
                            return Err(
                                "awaited dynamic array indices are not supported".to_owned()
                            );
                        }
                        let index = lower_num_expr(argument, types)?;
                        let span = types.span(node);
                        return match array_type {
                            Some(Type::NumberArray) => Ok(Expr::Num(NumExpr::DynamicIndex {
                                name,
                                index: Box::new(index),
                                span,
                            })),
                            Some(Type::BooleanArray) => Ok(Expr::Bool(BoolExpr::DynamicIndex {
                                name,
                                index: Box::new(index),
                                span,
                            })),
                            _ => unreachable!("array type checked above"),
                        };
                    };
                    if array_type == Some(Type::BooleanArray) {
                        return Ok(Expr::Bool(BoolExpr::ArrayIndex { name, index }));
                    }
                    return Ok(Expr::Index { name, index });
                }
                let index = array_index(argument)?;
                return Ok(Expr::Index { name, index });
            }
            let index = array_index(argument)?;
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
                if !types.is_bound(object_name)
                    && types.catches.borrow().iter().any(|name| name == object_name)
                {
                    return Ok(Expr::Field {
                        name: object_name.to_owned(),
                        field: property_name.to_owned(),
                    });
                }
                if let Some(value) = enum_member(object_name, property_name, types)? {
                    return Ok(value);
                }
                if let Some((temp, field_type)) =
                    types.record_field_binding(object_name, property_name)
                {
                    types.ensure_initialized(object_name)?;
                    return Ok(match field_type {
                        Type::Number => Expr::Num(NumExpr::Var(temp)),
                        Type::Boolean => Expr::Bool(BoolExpr::Var(temp)),
                        Type::String => Expr::Var(temp),
                        other => {
                            return Err(format!(
                                "record field {object_name}.{property_name} has unsupported type {other:?}"
                            ));
                        }
                    });
                }
                if property_name == "size" {
                    if let Some(size) = types.map_size(object_name) {
                        types.ensure_initialized(object_name)?;
                        return Ok(Expr::Num(NumExpr::Const(size as i128)));
                    }
                    if let Some(size) = types.set_size(object_name) {
                        types.ensure_initialized(object_name)?;
                        return Ok(Expr::Num(NumExpr::Const(size as i128)));
                    }
                }
                if let Some(bindings) = types.tuple_bindings(object_name)
                    && property_name == "length"
                {
                    types.ensure_initialized(object_name)?;
                    return Ok(Expr::Num(NumExpr::Const(bindings.len() as i128)));
                }
            }
            if object.kind() == Kind::Identifier && property.kind() == Kind::Identifier {
                let object_name = object.as_identifier().text();
                let property_name = property.as_identifier().text();
                if object_name == "Math" {
                    match property_name {
                        "PI" | "E" | "SQRT2" | "SQRT1_2" | "LN2" | "LN10" | "LOG2E" | "LOG10E" => {
                            return Ok(Expr::Num(NumExpr::Var(format!("Math.{property_name}"))));
                        }
                        _ => {}
                    }
                }
            }
            if property.kind() == Kind::Identifier && property.as_identifier().text() == "length" {
                if let Some(name) = local_operand(object) {
                    return Ok(Expr::Num(NumExpr::Length { name }));
                }
                if let Some(string_expr) = lower_string_expr(object, types) {
                    return Ok(Expr::Num(NumExpr::StringLength(Box::new(string_expr))));
                }
            }
            Err("only Math constants and array .length property access are supported".to_owned())
        }
        Kind::AsExpression => lower_expr(node.as_as_expression().expression(), types),
        Kind::SatisfiesExpression => lower_expr(node.as_satisfies_expression().expression(), types),
        Kind::NonNullExpression => lower_expr(node.as_non_null_expression().expression(), types),
        Kind::TypeAssertionExpression => lower_expr(node.as_type_assertion().expression(), types),
        Kind::ConditionalExpression => lower_conditional_expr(node, types),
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

fn try_array_index_literal(node: P<Node>) -> Result<Option<StaticOperand<usize>>, String> {
    let (node, awaits) = skip_awaits(node);
    match node.kind() {
        Kind::NumericLiteral => {
            let text = node.as_numeric_literal().text();
            let value = text
                .parse::<usize>()
                .map_err(|_| "array index must be a non-negative integer".to_owned())?;
            Ok(Some(StaticOperand { value, awaits }))
        }
        Kind::PrefixUnaryExpression
            if matches!(
                node.as_prefix_unary_expression().operator(),
                Kind::MinusToken | Kind::PlusToken
            ) =>
        {
            Err("array index must be a non-negative integer".to_owned())
        }
        _ => Ok(None),
    }
}

fn lower_call_name(callee: P<Node>, types: &Types<'_>) -> Result<String, String> {
    if callee.kind() == Kind::Identifier {
        return Ok(types.resolve_call_name(callee.as_identifier().text()));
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
        if !types.is_bound(object_name)
            && let Some(exports) = types.namespaces.get(object_name)
        {
            return exports.get(method).cloned().ok_or_else(|| {
                format!("namespace {object_name} has no exported function {method}")
            });
        }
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
    // The scanner stores the literal's value without its delimiters, so a
    // value that itself begins or ends with a quote must not be stripped.
    Some(node.as_string_literal().text().to_owned())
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
        Kind::SlashToken => Ok(Expr::Num(NumExpr::div_at(
            lower_num_expr(left, types)?,
            lower_num_expr(right, types)?,
            types.span(node),
        ))),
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
            lower_equality(left, right, true, operator == Kind::EqualsEqualsToken, types)
        }
        Kind::ExclamationEqualsToken | Kind::ExclamationEqualsEqualsToken => {
            lower_equality(left, right, false, operator == Kind::ExclamationEqualsToken, types)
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
    loose: bool,
    types: &Types<'_>,
) -> Result<Expr, String> {
    match (heap::reference(left, types)?, heap::reference(right, types)?) {
        (Some(a), Some(b)) => {
            if loose {
                // Both nullish sentinels compare equal only in loose equality.
                let absent = |v: NumExpr| BoolExpr::compare(CmpOp::Lt, v, NumExpr::Const(0));
                let same = BoolExpr::or(
                    BoolExpr::compare(CmpOp::Eq, a.clone(), b.clone()),
                    BoolExpr::and(absent(a), absent(b)),
                );
                return Ok(Expr::Bool(if equal { same } else { BoolExpr::not(same) }));
            }
            return Ok(Expr::Bool(BoolExpr::compare(
                if equal { CmpOp::Eq } else { CmpOp::Ne },
                a,
                b,
            )));
        }
        (None, None) => {}
        _ => return Err("cannot compare heap addresses and scalars".to_owned()),
    }
    if left.kind() == Kind::Identifier
        && right.kind() == Kind::Identifier
        && let (Some(a), Some(b)) = (
            types.allocation(left.as_identifier().text()),
            types.allocation(right.as_identifier().text()),
        )
    {
        return Ok(Expr::Bool(if (a == b) == equal { BoolExpr::True } else { BoolExpr::False }));
    }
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
        Kind::Identifier => {
            let name = node.as_identifier().text();
            if types.is_uninitialized(name) {
                return None;
            }
            Some(StringExpr::Var(name.to_owned()))
        }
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
        Kind::PropertyAccessExpression => {
            let access = node.as_property_access_expression();
            let object = access.expression();
            let property = access.name();
            if object.kind() == Kind::Identifier && property.kind() == Kind::Identifier {
                let (temp, field_type) = types.record_field_binding(
                    object.as_identifier().text(),
                    property.as_identifier().text(),
                )?;
                if field_type == Type::String {
                    return Some(StringExpr::Var(temp));
                }
            }
            None
        }
        Kind::ElementAccessExpression => {
            let access = node.as_element_access_expression();
            let target = access.expression();
            let index = array_index(access.argument_expression()).ok()?;
            if target.kind() == Kind::StringLiteral {
                if index.awaits > 0 {
                    return None;
                }
                let value = string_literal_value(target)?;
                return crate::js_string::code_unit_string(&value, index.value)
                    .map(StringExpr::Const);
            }
            if let Some(name) = local_operand(target) {
                if types.is_tuple(&name.value) {
                    let index = array_index(access.argument_expression()).ok()?;
                    if name.awaits > 0 || index.awaits > 0 {
                        return None;
                    }
                    let bindings = types.tuple_bindings(&name.value)?;
                    let (temp, ty) = bindings.get(index.value)?;
                    if *ty == Type::String {
                        return Some(StringExpr::Var(temp.clone()));
                    }
                    return None;
                }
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
            let argument_count = call.arguments().nodes().len();
            if method == "split" && !(1..=2).contains(&argument_count) {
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
    if node.kind() == Kind::AwaitExpression
        && let Some((rejected, value)) = protocol::awaited(node, types)?
    {
        if rejected {
            return Err("nested rejection requires a separate await statement".to_owned());
        }
        return expr_to_bool(value);
    }
    match node.kind() {
        Kind::AwaitExpression => Ok(BoolExpr::Await(Box::new(lower_bool_expr(
            node.as_await_expression().expression(),
            types,
        )?))),
        Kind::TrueKeyword => Ok(BoolExpr::True),
        Kind::FalseKeyword => Ok(BoolExpr::False),
        Kind::Identifier => {
            let name = node.as_identifier().text();
            types.ensure_initialized(name)?;
            Ok(BoolExpr::Var(name.to_owned()))
        }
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
        Kind::CallExpression
        | Kind::ElementAccessExpression
        | Kind::PropertyAccessExpression
        | Kind::ConditionalExpression => {
            let expression = lower_expr(node, types)?;
            expr_to_bool(expression)
        }
        Kind::AsExpression => lower_bool_expr(node.as_as_expression().expression(), types),
        Kind::SatisfiesExpression => {
            lower_bool_expr(node.as_satisfies_expression().expression(), types)
        }
        Kind::NonNullExpression => {
            lower_bool_expr(node.as_non_null_expression().expression(), types)
        }
        Kind::TypeAssertionExpression => {
            lower_bool_expr(node.as_type_assertion().expression(), types)
        }
        other => Err(format!("unsupported boolean expression {other:?}")),
    }
}

fn lower_num_expr(node: P<Node>, types: &Types<'_>) -> Result<NumExpr, String> {
    if node.kind() == Kind::AwaitExpression
        && let Some((rejected, value)) = protocol::awaited(node, types)?
    {
        if rejected {
            return Err("nested rejection requires a separate await statement".to_owned());
        }
        return expr_to_num(value);
    }
    match node.kind() {
        Kind::AwaitExpression => Ok(NumExpr::Await(Box::new(lower_num_expr(
            node.as_await_expression().expression(),
            types,
        )?))),
        Kind::NumericLiteral => {
            let text = node.as_numeric_literal().text();
            if types.arithmetic != crate::ir::Arithmetic::Kernel && text.contains(['.', 'e', 'E']) {
                return Ok(NumExpr::Decimal(text.to_owned()));
            }
            let value =
                text.parse::<i128>().map_err(|_| format!("invalid numeric literal {text}"))?;
            Ok(NumExpr::Const(value))
        }
        Kind::Identifier => {
            let name = node.as_identifier().text();
            types.ensure_initialized(name)?;
            Ok(NumExpr::Var(name.to_owned()))
        }
        Kind::ParenthesizedExpression => {
            lower_num_expr(node.as_parenthesized_expression().expression(), types)
        }
        Kind::PrefixUnaryExpression => {
            let unary = node.as_prefix_unary_expression();
            match unary.operator() {
                Kind::MinusToken => Ok(NumExpr::neg(lower_num_expr(unary.operand(), types)?)),
                Kind::PlusToken => {
                    if node_type(unary.operand(), types) != Some(Type::Number) {
                        return Err("unary plus is only supported on numbers".to_owned());
                    }
                    lower_num_expr(unary.operand(), types)
                }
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
                Kind::SlashToken => Ok(NumExpr::div_at(
                    lower_num_expr(binary.left(), types)?,
                    lower_num_expr(binary.right(), types)?,
                    types.span(node),
                )),
                _ => {
                    let expression = lower_expr(node, types)?;
                    expr_to_num(expression)
                }
            }
        }
        Kind::CallExpression
        | Kind::ElementAccessExpression
        | Kind::PropertyAccessExpression
        | Kind::ConditionalExpression => {
            let expression = lower_expr(node, types)?;
            expr_to_num(expression)
        }
        Kind::AsExpression => lower_num_expr(node.as_as_expression().expression(), types),
        Kind::SatisfiesExpression => {
            lower_num_expr(node.as_satisfies_expression().expression(), types)
        }
        Kind::NonNullExpression => {
            lower_num_expr(node.as_non_null_expression().expression(), types)
        }
        Kind::TypeAssertionExpression => {
            lower_num_expr(node.as_type_assertion().expression(), types)
        }
        other => Err(format!("unsupported numeric expression {other:?}")),
    }
}

fn expr_to_bool(expression: Expr) -> Result<BoolExpr, String> {
    match expression {
        Expr::Await(inner) => Ok(BoolExpr::Await(Box::new(expr_to_bool(*inner)?))),
        Expr::Bool(boolean) => Ok(boolean),
        Expr::Var(name) => Ok(BoolExpr::Var(name)),
        Expr::Call { name, args, span } => {
            if let Some((object, method)) = name.rsplit_once('.')
                && object != "Math"
                && is_number_returning_method(method)
            {
                return Err("a number is not a boolean expression".to_owned());
            }
            Ok(BoolExpr::Call { name, args, span })
        }
        Expr::Num(_) => Err("expected a boolean expression".to_owned()),
        Expr::Array(_) | Expr::BoolArray(_) => {
            Err("an array is not a boolean expression".to_owned())
        }
        Expr::Record(_) | Expr::Field { .. } => {
            Err("an object is not a boolean expression".to_owned())
        }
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
        Expr::Call { name, args, span } => {
            if let Some((object, method)) = name.rsplit_once('.')
                && object != "Math"
                && is_boolean_returning_method(method)
            {
                return Err("a boolean is not a numeric expression".to_owned());
            }
            Ok(NumExpr::Call { name, args, span })
        }
        Expr::Bool(_) => Err("expected a numeric expression".to_owned()),
        Expr::Array(_) | Expr::BoolArray(_) => {
            Err("an array is not a numeric expression".to_owned())
        }
        Expr::Record(_) | Expr::Field { .. } => {
            Err("an object is not a numeric expression".to_owned())
        }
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
        Expr::Call { name, args, .. } => {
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
        | Expr::BoolArray(_)
        | Expr::Record(_)
        | Expr::Field { .. }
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
            let mut args = vec![Expr::StringValue(Box::new(separator.clone()))];
            if let Some(limit) = limit {
                args.push(Expr::Num(limit.clone()));
            }
            Some(StringExpr::Method { object: object.clone(), method: "split".to_owned(), args })
        }
        Expr::Call { name, args, .. } => {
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
        | Expr::BoolArray(_)
        | Expr::Record(_)
        | Expr::Field { .. }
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
        Expr::Var(name) => types.lookup(name),
        Expr::Num(_) => Some(Type::Number),
        Expr::Bool(_) => Some(Type::Boolean),
        Expr::Array(_) => Some(Type::NumberArray),
        Expr::BoolArray(_) => Some(Type::BooleanArray),
        Expr::StringArray(_) | Expr::StringSplit { .. } => Some(Type::StringArray),
        Expr::Record(_) => Some(Type::Record),
        Expr::Field { name, field } => types.record_field(name, field),
        Expr::Index { name, .. } => match types.lookup(&name.value) {
            Some(Type::String | Type::StringArray) => Some(Type::String),
            Some(Type::NumberArray) => Some(Type::Number),
            Some(Type::BooleanArray) => Some(Type::Boolean),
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
        Kind::Identifier => types.lookup(node.as_identifier().text()),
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
                let tuple_name = target.as_identifier().text();
                if types.is_tuple(tuple_name) {
                    return tuple_element_type(tuple_name, access.argument_expression(), types);
                }
                match types.lookup(tuple_name) {
                    Some(Type::String | Type::StringArray) => Some(Type::String),
                    Some(Type::NumberArray) => Some(Type::Number),
                    Some(Type::BooleanArray) => Some(Type::Boolean),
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
                if object.kind() == Kind::Identifier
                    && let Some(field_type) =
                        types.record_field(object.as_identifier().text(), property_name)
                {
                    return Some(field_type);
                }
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
            } else if is_boolean_array_literal(elements, types) {
                Some(Type::BooleanArray)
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
