//! The `tsrs --proof` command.

use std::fmt::Write as _;

use crate::cache::CertificateCache;
use crate::compiler;
use crate::compiler::ProofCompilerOptions;
use crate::js::emit_ts;
use crate::vc::{FunctionStatus, Mode, ProgramCertificate, ProgramReport, issue_certificate};
use crate::verify::{
    ProjectFile, ProofDiagnostic, TrustedBaseReport, emit_project_js, format_report,
    proof_diagnostics, trusted_base_report, verify_project_outcome,
    verify_project_outcome_with_cache, verify_source_with_program_with_options,
    verify_source_with_program_with_options_cached,
};

use serde::Serialize;

fn function_label(function: &crate::ir::Function) -> String {
    match (&function.module_path, &function.source_name) {
        (Some(path), Some(source)) if source != &function.name => {
            format!("{path}:{source} ({})", function.name)
        }
        (Some(path), _) => format!("{path}:{}", function.name),
        _ => function.name.clone(),
    }
}

fn read_certificate_file(path: &str) -> Result<String, String> {
    let metadata = std::fs::metadata(path).map_err(|error| format!("cannot read: {error}"))?;
    if metadata.len() > crate::vc::MAX_CERTIFICATE_JSON_BYTES as u64 {
        return Err(format!(
            "certificate file exceeds {} bytes",
            crate::vc::MAX_CERTIFICATE_JSON_BYTES
        ));
    }
    std::fs::read_to_string(path).map_err(|error| format!("cannot read: {error}"))
}

fn filter_report(report: &ProgramReport, filter: Option<&str>) -> ProgramReport {
    let Some(filter) = filter else {
        return report.clone();
    };
    let mut filtered = report.clone();
    filtered.functions.retain(|function| {
        function.name.contains(filter)
            || function.source_name.as_deref().is_some_and(|name| name.contains(filter))
            || function.module_path.as_deref().is_some_and(|path| path.contains(filter))
    });
    filtered.core.retain(|core| core.function.contains(filter));
    filtered
}

#[derive(Serialize)]
struct JsonReport<'a> {
    schema_version: u32,
    quality: &'a crate::analysis::Quality,
    report: &'a ProgramReport,
    coverage: crate::quality::Coverage,
    failed_contracts: std::collections::BTreeMap<&'a str, serde_json::Value>,
    diagnostics: Vec<ProofDiagnostic>,
    trusted_base: TrustedBaseReport,
    filter: Option<&'a str>,
}

fn render_report(
    quality: &crate::analysis::Quality,
    report: &ProgramReport,
    program: &crate::ir::Program,
    json: bool,
    list_obligations: bool,
    filter: Option<&str>,
    trusted_base_output: bool,
) -> String {
    let filtered = filter_report(report, filter);
    if json {
        return serde_json::to_string_pretty(&JsonReport {
            schema_version: 2,
            quality,
            report: &filtered,
            coverage: crate::quality::Coverage::measure(program, report),
            failed_contracts: program
                .functions
                .iter()
                .filter(|f| {
                    filtered
                        .functions
                        .iter()
                        .any(|e| e.name == f.name && e.status == FunctionStatus::Failed)
                })
                .filter_map(|f| {
                    let mut value = serde_json::to_value(f).ok()?;
                    if let Some(script) = f.collection_query.as_ref().and_then(|q| q.first()) {
                        let lines = |tag: &str| {
                            script
                                .lines()
                                .filter_map(|s| s.strip_prefix(tag))
                                .map(String::from)
                                .collect::<Vec<_>>()
                        };
                        value["clauses"] = serde_json::json!(lines(";@contract "));
                        value["sources"] = serde_json::json!(lines(";@source "));
                        value.as_object_mut()?.remove("body");
                    }
                    Some((f.name.as_str(), value))
                })
                .collect(),
            diagnostics: proof_diagnostics(&filtered),
            trusted_base: trusted_base_report(program, &filtered),
            filter,
        })
        .unwrap_or_else(|_| format_report(&filtered));
    }
    if trusted_base_output {
        let base = trusted_base_report(program, &filtered);
        let mut out = String::new();
        let _ = writeln!(
            out,
            "trusted base: compiler_and_emitter_trusted={} javascript_engine_trusted={}",
            base.compiler_and_emitter_trusted, base.javascript_engine_trusted
        );
        for note in &base.notes {
            let _ = writeln!(out, "note: {note}");
        }
        for function in &base.functions {
            let label = function.module_path.as_deref().map_or_else(
                || function.function.clone(),
                |path| format!("{path}:{}", function.function),
            );
            let _ = writeln!(
                out,
                "{label}: status={:?} core_validated={} assumptions={}",
                function.status,
                function.core_validated,
                function.assumptions.join("; ")
            );
        }
        return out;
    }
    if list_obligations {
        let mut out = String::new();
        for function in &filtered.functions {
            let label = function
                .module_path
                .as_deref()
                .map_or_else(|| function.name.clone(), |path| format!("{path}:{}", function.name));
            for obligation in &function.obligations {
                let status = if obligation.proved { "ok" } else { "FAILED" };
                let location = function.module_path.as_deref().map_or_else(
                    || format!("{}:{}", obligation.line, obligation.column),
                    |path| format!("{path}:{}:{}", obligation.line, obligation.column),
                );
                let _ = writeln!(
                    out,
                    "{label} {} [{}] {}: {}",
                    obligation.name, status, location, obligation.goal
                );
            }
        }
        return out;
    }
    format_report(&filtered)
}

fn print_cache_stats(cache: Option<&CertificateCache>, json: bool) {
    if let Some(cache) = cache {
        let stats = cache.stats();
        let message = format!(
            "proof certificate cache: {} hit(s), {} miss(es), {} stale",
            stats.hits, stats.misses, stats.stale
        );
        if json {
            eprintln!("{message}");
        } else {
            println!("{message}");
        }
    }
}

const USAGE: &str = "\
usage: tsrs --proof [--proof-mode gradual|strict|off] [--proof-emit-js <out.js>]
                   [--proof-model-ast <file.ts>]
                   [--proof-strict|--proof-no-strict] [--proof-target <target>]
                   [--proof-module <module>] [--proof-lib <lib,...>]
                   [--proof-file-path <relative.ts>]
                   [--proof-project-root <dir>]
                   [--proof-discover]
                   [--proof-coverage] [--proof-min-coverage 0..100]
                   [--proof-quality] [--proof-strength] [--proof-infer]
                   [--proof-no-assumptions] [--proof-no-trusted]
                   [--proof-strict-coverage] [--proof-reject-vacuous]
                   [--proof-equivalent before.ts after.ts]
                   [--proof-refactor --base HEAD [--head REV --proof-project-root DIR ENTRY.ts]]
                   [--proof-public] [--proof-api-save file] [--proof-api-check file]
                   [--proof-jobs 1..64] [--proof-timeout-ms n] [--proof-memory-mb n]
                   [--proof-save-certificates <file.json>]
                   [--proof-emit-lean <Goals.lean>]
                   [--proof-replay-certificates <file.json>]
                   [--proof-cache-dir <dir>] [--proof-clean-cache]
                   [--proof-json] [--proof-list-obligations]
                   [--proof-filter <text>] [--proof-trusted-base] <file.ts>...

Verifies the annotated TypeScript subset.  Annotations are comments:
  // @requires <formula>
  // @ensures <formula>
  // @invariant <formula>      before a while loop
  // @decreases <num-expr>     before a while loop (required for @total)
  // @assert <formula>         before a statement
  // @assume <formula>         before a statement (records an axiom)
  // @trusted                  the function's contract is an axiom
  // @verified                 verify this function even without contracts
  // @total                    termination and no-panic obligations
  // @never_panics             no-panic obligations

--proof-runtime-only --proof-emit-js <path> preserves native implementations
and adds exported checked_<name> wrappers. No static verification is performed.

The normal tsrs checker validates each input file first.  --proof-emit-js
generates instrumented TypeScript with runtime contract checks and emits it
with the normal tsrs emitter.  It expects exactly one input file.  The
--proof-strict, --proof-target, --proof-module, --proof-lib and
--proof-file-path options select the virtual proof compiler options (defaults:
strict, target esnext, module esnext, lib esnext, input.ts).
--proof-project-root <dir> verifies all input files as one project: paths are
relative to <dir>, the first input is the entry, and relative named imports,
re-exports and default exports are supported.
--proof-save-certificates writes JSON proof certificates for verified functions;
--proof-replay-certificates checks a saved certificate file without proof search.
--proof-cache-dir stores and reuses content-addressed certificates across runs;
--proof-clean-cache clears cache entries owned by the proof cache first.
--proof-json prints the report and diagnostics as JSON; --proof-list-obligations
prints one line per obligation; --proof-filter limits displayed functions to
ones whose canonical name, source name or module path contains <text>;
--proof-trusted-base prints what the proof pipeline trusts per function.
";

/// Run the proof command and return a process exit code.
pub fn run(args: &[String]) -> i32 {
    if args.first().is_some_and(|s| s == "--proof-model-ast") {
        let [_, path] = args else {
            eprintln!("usage: tsrs --proof --proof-model-ast <file.ts>");
            return 1;
        };
        let options = crate::compiler::ProofCompilerOptions {
            lib: vec!["esnext".into(), "dom".into()],
            ..Default::default()
        };
        match std::fs::read_to_string(path).map_err(|e| e.to_string()).and_then(|source| {
            crate::compiler::with_checked_source_options(
                path,
                &source,
                &options,
                crate::lower::model_tree,
            )
        }) {
            Ok(tree) => {
                println!("{tree}");
                return 0;
            }
            Err(message) => {
                eprintln!("{message}");
                return 1;
            }
        }
    }
    let mut refactor = false;
    let mut base = None;
    let mut head = None;
    let mut policy = crate::quality::Options::default();
    let mut mode = Mode::Gradual;
    let mut runtime_only = false;
    let mut lean_path = None;
    let mut emit_js_path: Option<String> = None;
    let mut save_certificates_path: Option<String> = None;
    let mut replay_certificates_path: Option<String> = None;
    let mut files = Vec::new();
    let mut compiler_options = ProofCompilerOptions::default();
    let mut file_path_set = false;
    let mut discover = false;
    let mut project_root: Option<String> = None;
    let mut cache_dir: Option<String> = None;
    let mut clean_cache = false;
    let mut json_output = false;
    let mut list_obligations = false;
    let mut function_filter: Option<String> = None;
    let mut trusted_base_output = false;
    let mut index = 0;
    while index < args.len() {
        let argument = &args[index];
        if argument == "--proof-help" || argument == "-h" || argument == "--help" {
            print!("{USAGE}");
            return 0;
        }
        let (key, inline) =
            argument.split_once('=').map_or((argument.as_str(), None), |(k, v)| (k, Some(v)));
        if matches!(
            key,
            "--base"
                | "--head"
                | "--proof-jobs"
                | "--proof-timeout-ms"
                | "--proof-memory-mb"
                | "--proof-min-coverage"
                | "--proof-api-check"
                | "--proof-api-save"
        ) {
            let Some(v) = inline
                .or_else(|| args.get(index + 1).map(String::as_str))
                .filter(|v| !v.is_empty() && !v.starts_with('-'))
            else {
                eprintln!("error: {key} needs a value");
                return 1;
            };
            match (key, v.parse::<u32>()) {
                ("--base", _) => base = Some(v.to_owned()),
                ("--head", _) => head = Some(v.to_owned()),
                ("--proof-jobs", Ok(n @ 1..=64)) => policy.limits.jobs = n as usize,
                ("--proof-timeout-ms", Ok(n @ 1..=3_600_000)) => {
                    policy.limits.timeout = u64::from(n);
                }
                ("--proof-memory-mb", Ok(n @ 1..=1_048_576)) => policy.limits.memory = Some(n),
                ("--proof-min-coverage", Ok(n @ 0..=100)) => policy.minimum = Some(n as usize),
                ("--proof-api-save", _) => policy.save = Some(v.to_owned()),
                ("--proof-api-check", _) => policy.check = Some(v.to_owned()),
                _ => {
                    eprintln!("error: invalid {key} value");
                    return 1;
                }
            }
            index += if inline.is_some() { 1 } else { 2 };
            continue;
        }
        let toggle = match argument.as_str() {
            "--proof-refactor" => Some(&mut refactor),
            "--proof-quality" => Some(&mut policy.quality),
            "--proof-strength" => Some(&mut policy.strength),
            "--proof-infer" => Some(&mut policy.infer),
            "--proof-no-assumptions" => Some(&mut policy.no_assumptions),
            "--proof-no-trusted" => Some(&mut policy.no_trusted),
            "--proof-reject-vacuous" => Some(&mut policy.reject_vacuous),
            "--proof-strict-coverage" => Some(&mut policy.strict_coverage),
            "--proof-equivalent" => Some(&mut policy.equivalent),
            _ => None,
        };
        if let Some(flag) = toggle {
            *flag = true;
            index += 1;
            continue;
        }
        if argument == "--proof-public" || argument == "--proof-coverage" {
            policy.public |= argument == "--proof-public";
            policy.coverage |= argument == "--proof-coverage";
            index += 1;
            continue;
        }
        if argument == "--proof-discover" {
            discover = true;
            index += 1;
            continue;
        }
        if argument == "--proof-runtime-only" {
            runtime_only = true;
            index += 1;
            continue;
        }
        if argument == "--proof-mode" {
            let Some(value) = args.get(index + 1) else {
                eprintln!("error: --proof-mode expects gradual, strict or off");
                return 1;
            };
            let Some(parsed) = Mode::parse(value) else {
                eprintln!("error: unknown proof mode {value:?}");
                return 1;
            };
            mode = parsed;
            index += 2;
            continue;
        }
        if let Some(value) = argument.strip_prefix("--proof-mode=") {
            let Some(parsed) = Mode::parse(value) else {
                eprintln!("error: unknown proof mode {value:?}");
                return 1;
            };
            mode = parsed;
            index += 1;
            continue;
        }
        if argument == "--proof-emit-lean" || argument.starts_with("--proof-emit-lean=") {
            let path = if let Some(value) = argument.strip_prefix("--proof-emit-lean=") {
                Some(value)
            } else {
                index += 1;
                args.get(index).map(String::as_str)
            };
            let Some(path) = path.filter(|path| {
                std::path::Path::new(path)
                    .extension()
                    .is_some_and(|ext| ext.eq_ignore_ascii_case("lean"))
            }) else {
                eprintln!("error: --proof-emit-lean expects an output .lean file");
                return 1;
            };
            lean_path = Some(path);
            index += 1;
            continue;
        }
        if argument == "--proof-emit-js" {
            let Some(value) = args.get(index + 1) else {
                eprintln!("error: --proof-emit-js expects an output path");
                return 1;
            };
            emit_js_path = Some(value.clone());
            index += 2;
            continue;
        }
        if let Some(value) = argument.strip_prefix("--proof-emit-js=") {
            if value.is_empty() {
                eprintln!("error: --proof-emit-js expects an output path");
                return 1;
            }
            emit_js_path = Some(value.to_owned());
            index += 1;
            continue;
        }
        if argument == "--proof-strict" {
            compiler_options.strict = true;
            index += 1;
            continue;
        }
        if argument == "--proof-no-strict" {
            compiler_options.strict = false;
            index += 1;
            continue;
        }
        if argument == "--proof-target" || argument == "--proof-module" {
            let Some(value) = args.get(index + 1) else {
                eprintln!("error: {argument} expects a value");
                return 1;
            };
            if argument == "--proof-target" {
                compiler_options.target.clone_from(value);
            } else {
                compiler_options.module.clone_from(value);
            }
            index += 2;
            continue;
        }
        if let Some(value) = argument
            .strip_prefix("--proof-target=")
            .or_else(|| argument.strip_prefix("--proof-module="))
        {
            if argument.starts_with("--proof-target=") {
                value.clone_into(&mut compiler_options.target);
            } else {
                value.clone_into(&mut compiler_options.module);
            }
            index += 1;
            continue;
        }
        if argument == "--proof-lib" {
            let Some(value) = args.get(index + 1) else {
                eprintln!("error: --proof-lib expects a comma-separated value");
                return 1;
            };
            compiler_options.lib = value.split(',').map(str::trim).map(str::to_owned).collect();
            index += 2;
            continue;
        }
        if let Some(value) = argument.strip_prefix("--proof-lib=") {
            compiler_options.lib = value.split(',').map(str::trim).map(str::to_owned).collect();
            index += 1;
            continue;
        }
        if argument == "--proof-file-path" {
            let Some(value) = args.get(index + 1) else {
                eprintln!("error: --proof-file-path expects a project-relative path");
                return 1;
            };
            compiler_options.file_path.clone_from(value);
            file_path_set = true;
            index += 2;
            continue;
        }
        if let Some(value) = argument.strip_prefix("--proof-file-path=") {
            value.clone_into(&mut compiler_options.file_path);
            file_path_set = true;
            index += 1;
            continue;
        }
        if argument == "--proof-save-certificates" || argument == "--proof-replay-certificates" {
            let Some(value) = args.get(index + 1) else {
                eprintln!("error: {argument} expects a file path");
                return 1;
            };
            if argument == "--proof-save-certificates" {
                save_certificates_path = Some(value.clone());
            } else {
                replay_certificates_path = Some(value.clone());
            }
            index += 2;
            continue;
        }
        if let Some(value) = argument
            .strip_prefix("--proof-save-certificates=")
            .or_else(|| argument.strip_prefix("--proof-replay-certificates="))
        {
            if value.is_empty() {
                eprintln!("error: certificate file path must not be empty");
                return 1;
            }
            if argument.starts_with("--proof-save-certificates=") {
                save_certificates_path = Some(value.to_owned());
            } else {
                replay_certificates_path = Some(value.to_owned());
            }
            index += 1;
            continue;
        }
        if argument == "--proof-project-root" {
            let Some(value) = args.get(index + 1) else {
                eprintln!("error: --proof-project-root expects a directory");
                return 1;
            };
            project_root = Some(value.clone());
            index += 2;
            continue;
        }
        if let Some(value) = argument.strip_prefix("--proof-project-root=") {
            if value.is_empty() {
                eprintln!("error: --proof-project-root expects a directory");
                return 1;
            }
            project_root = Some(value.to_owned());
            index += 1;
            continue;
        }
        if argument == "--proof-cache-dir" || argument == "--proof-filter" {
            let Some(value) = args.get(index + 1) else {
                eprintln!("error: {argument} expects a value");
                return 1;
            };
            if value.is_empty() {
                eprintln!("error: {argument} expects a non-empty value");
                return 1;
            }
            if argument == "--proof-cache-dir" {
                cache_dir = Some(value.clone());
            } else {
                function_filter = Some(value.clone());
            }
            index += 2;
            continue;
        }
        if let Some(value) = argument.strip_prefix("--proof-cache-dir=") {
            if value.is_empty() {
                eprintln!("error: --proof-cache-dir expects a directory");
                return 1;
            }
            cache_dir = Some(value.to_owned());
            index += 1;
            continue;
        }
        if let Some(value) = argument.strip_prefix("--proof-filter=") {
            if value.is_empty() {
                eprintln!("error: --proof-filter expects non-empty text");
                return 1;
            }
            function_filter = Some(value.to_owned());
            index += 1;
            continue;
        }
        if argument == "--proof-clean-cache" {
            clean_cache = true;
            index += 1;
            continue;
        }
        if argument == "--proof-json" {
            json_output = true;
            index += 1;
            continue;
        }
        if argument == "--proof-list-obligations" {
            list_obligations = true;
            index += 1;
            continue;
        }
        if argument == "--proof-trusted-base" {
            trusted_base_output = true;
            index += 1;
            continue;
        }
        if argument.starts_with('-') {
            eprintln!("error: unknown proof option {argument:?}");
            return 1;
        }
        files.push(argument.clone());
        index += 1;
    }
    if head.is_some() && (!refactor || project_root.is_none() || files.is_empty()) {
        eprintln!("error: --head requires --proof-refactor --proof-project-root DIR ENTRY.ts");
        return 1;
    }
    if base.is_some() && !refactor || refactor && policy.equivalent {
        eprintln!(
            "error: use --base only with --proof-refactor, separately from --proof-equivalent"
        );
        return 1;
    }
    policy.equivalent |= refactor;
    let _limits = crate::quality::configure(policy.limits);
    let _observations = crate::smt::record(policy.strength || policy.equivalent);
    if policy.equivalent {
        let linked = refactor && project_root.is_some() && !files.is_empty();
        if (!linked && files.len() != if refactor { 0 } else { 2 })
            || policy.analysis()
            || policy.api()
            || policy.coverage
            || policy.minimum.is_some()
            || (project_root.is_some() && !linked)
            || mode == Mode::Off
            || runtime_only
            || emit_js_path.is_some()
            || lean_path.is_some()
            || replay_certificates_path.is_some()
            || save_certificates_path.is_some()
            || cache_dir.is_some()
            || clean_cache
            || file_path_set
            || (discover && !linked)
            || list_obligations
            || function_filter.is_some()
            || trusted_base_output
        {
            if refactor {
                eprintln!(
                    "error: --proof-refactor accepts --base, solver and compiler options, --proof-json and optionally --proof-project-root DIR ENTRY.ts [ROOTS...]"
                );
                return 1;
            }
            eprintln!(
                "error: --proof-equivalent requires two standalone input files and no other analysis or emission"
            );
            return 1;
        }
        if refactor {
            return crate::refactor::run(
                base.as_deref().unwrap_or("HEAD"),
                head.as_deref(),
                &compiler_options,
                mode,
                json_output,
                project_root.as_deref().map(|root| (root, files.as_slice())),
            );
        }
        let load = |path: &str| {
            let text = std::fs::read_to_string(path).map_err(|e| e.to_string())?;
            crate::compiler::with_checked_source_options(
                path,
                &text,
                &compiler_options,
                crate::lower::lower_source_file,
            )
        };
        let result = (|| crate::smt::compare_programs(&load(&files[0])?, &load(&files[1])?))();
        if json_output {
            println!(
                "{}",
                serde_json::json!({"equivalent":match &result {Ok(_)=>Some(true),Err(e) if e.contains(": Z3 found a counterexample")=>Some(false),Err(_)=>None},"functions":result.as_ref().ok(),"error":result.as_ref().err()})
            );
        } else {
            match &result {
                Ok(names) => println!("Equivalent (JS SameValue): {}", names.join(", ")),
                Err(e) => eprintln!("equivalence not established: {e}"),
            }
        }
        return i32::from(result.is_err());
    }
    if (policy.analysis() || policy.api() || policy.coverage || policy.minimum.is_some())
        && (runtime_only
            || replay_certificates_path.is_some()
            || mode == Mode::Off
            || (files.len() != 1 && project_root.is_none()))
    {
        eprintln!("error: proof policies require one active file or one linked project");
        return 1;
    }
    if discover && project_root.is_none() {
        eprintln!("error: --proof-discover requires --proof-project-root");
        return 1;
    }
    if files.is_empty() {
        eprintln!("{USAGE}");
        return 1;
    }
    if emit_js_path.is_some() && files.len() != 1 && project_root.is_none() {
        eprintln!("error: --proof-emit-js expects exactly one input file");
        return 1;
    }
    if file_path_set && files.len() != 1 {
        eprintln!("error: --proof-file-path expects exactly one input file");
        return 1;
    }
    if save_certificates_path.is_some() && files.len() != 1 && project_root.is_none() {
        eprintln!("error: --proof-save-certificates expects exactly one input file");
        return 1;
    }
    if replay_certificates_path.is_some() && files.len() != 1 && project_root.is_none() {
        eprintln!("error: --proof-replay-certificates expects exactly one input file");
        return 1;
    }
    if save_certificates_path.is_some() && replay_certificates_path.is_some() {
        eprintln!(
            "error: --proof-save-certificates and --proof-replay-certificates cannot be combined"
        );
        return 1;
    }
    if let Err(error) = compiler_options.validate() {
        eprintln!("error: {error}");
        return 1;
    }
    if lean_path.is_some()
        && (runtime_only
            || project_root.is_some()
            || files.len() != 1
            || replay_certificates_path.is_some()
            || mode == Mode::Off)
    {
        eprintln!("error: Lean export requires one proof source and active verification");
        return 1;
    }
    if runtime_only {
        if files.len() != 1
            || project_root.is_some()
            || save_certificates_path.is_some()
            || replay_certificates_path.is_some()
            || cache_dir.is_some()
            || clean_cache
            || json_output
            || list_obligations
            || trusted_base_output
            || function_filter.is_some()
            || args.iter().any(|arg| arg == "--proof-mode" || arg.starts_with("--proof-mode="))
        {
            eprintln!(
                "error: runtime-only emission cannot be combined with proof, project or report options"
            );
            return 1;
        }
        let Some(path) = emit_js_path else {
            eprintln!("error: --proof-runtime-only requires --proof-emit-js");
            return 1;
        };
        let file = &files[0];
        if let (Ok(input), Ok(output)) = (std::fs::canonicalize(file), std::fs::canonicalize(&path))
            && input == output
        {
            eprintln!("error: runtime output would overwrite the input");
            return 1;
        }
        let result = std::fs::read_to_string(file)
            .map_err(|e| e.to_string())
            .and_then(|source| crate::js::emit_runtime_js(file, &source, &compiler_options))
            .and_then(|js| std::fs::write(&path, js).map_err(|e| e.to_string()));
        return match result {
            Ok(()) => {
                println!("wrote {path} with checked_ entry points (runtime only, no static proof)");
                0
            }
            Err(error) => {
                eprintln!("error: {error}");
                1
            }
        };
    }
    if clean_cache && cache_dir.is_none() {
        eprintln!("error: --proof-clean-cache requires --proof-cache-dir");
        return 1;
    }
    let cache = cache_dir.as_ref().map(CertificateCache::new);
    if let Some(cache) = &cache
        && clean_cache
        && let Err(error) = cache.clear()
    {
        eprintln!("error: {error}");
        return 1;
    }
    if let Some(root) = &project_root {
        let root = match std::fs::canonicalize(root) {
            Ok(root) => root,
            Err(error) => {
                eprintln!("error: {root}: cannot resolve project root: {error}");
                return 1;
            }
        };
        let mut project_files = Vec::new();
        for file in &files {
            let Ok(canonical) = std::fs::canonicalize(file) else {
                eprintln!("error: {file}: cannot resolve");
                return 1;
            };
            let Ok(relative) = canonical.strip_prefix(&root) else {
                eprintln!("error: {file} is outside project root");
                return 1;
            };
            let path = relative.to_string_lossy().replace('\\', "/");
            if path.is_empty() {
                eprintln!("error: {file} does not name a file under the project root");
                return 1;
            }
            let source = match std::fs::read_to_string(&canonical) {
                Ok(source) => source,
                Err(error) => {
                    eprintln!("error: {file}: cannot read: {error}");
                    return 1;
                }
            };
            project_files.push(ProjectFile { path, source });
        }
        if discover && let Err(e) = crate::lower::discover(&root, &mut project_files) {
            eprintln!("error: {e}");
            return 1;
        }
        let entry = project_files[0].path.clone();
        if let Some(certificate_path) = &replay_certificates_path {
            let sources: Vec<(String, String)> =
                project_files.iter().map(|file| (file.path.clone(), file.source.clone())).collect();
            let program = match compiler::with_checked_project_sources(
                &sources,
                &entry,
                &compiler_options,
                |sources| crate::lower::lower_module_source_files(sources, &entry),
            ) {
                Ok(program) => program,
                Err(error) => {
                    eprintln!("error: {error}");
                    return 1;
                }
            };
            let json = match read_certificate_file(certificate_path) {
                Ok(json) => json,
                Err(error) => {
                    eprintln!("error: {certificate_path}: cannot read: {error}");
                    return 1;
                }
            };
            let certificates = match ProgramCertificate::from_json(&json) {
                Ok(certificates) => certificates,
                Err(error) => {
                    eprintln!("error: {certificate_path}: {error}");
                    return 1;
                }
            };
            if let Err(error) = certificates.replay_all(&program, mode) {
                eprintln!("error: certificate replay failed: {error}");
                return 1;
            }
            for function in &program.functions {
                let label = function_label(function);
                if !certificates.contains(&function.name) {
                    if function.trusted {
                        println!("certificate {label}: trusted (no certificate required)");
                    } else {
                        println!("certificate {label}: not certified");
                    }
                    continue;
                }
                println!("certificate {label}: replayed");
            }
            return 0;
        }
        let project_result = if let Some(cache) = &cache {
            verify_project_outcome_with_cache(
                &project_files,
                &entry,
                mode,
                &compiler_options,
                cache,
            )
        } else {
            verify_project_outcome(&project_files, &entry, mode, &compiler_options)
        };
        match project_result {
            Ok(outcome) => {
                let mut quality = policy.evidence(&outcome.program, &outcome.report, json_output);
                if policy.strength {
                    crate::mutations::probe(
                        &mut quality,
                        &outcome.program,
                        &project_files,
                        Some(&entry),
                        &compiler_options,
                        mode,
                    );
                }
                print!(
                    "{}",
                    render_report(
                        &quality,
                        &outcome.report,
                        &outcome.program,
                        json_output,
                        list_obligations,
                        function_filter.as_deref(),
                        trusted_base_output
                    )
                );
                if let Err(e) = policy.audit(
                    &outcome.program,
                    &outcome.report,
                    Some(&outcome.exports),
                    json_output,
                    &quality,
                ) {
                    eprintln!("error: {e}");
                    return 1;
                }
                if outcome.report.has_failures() {
                    if emit_js_path.is_some() {
                        eprintln!("error: not emitting JavaScript because verification failed");
                    }
                    if save_certificates_path.is_some() {
                        eprintln!("error: not saving certificates because verification failed");
                    }
                    return 1;
                }
                if let Some(path) = &emit_js_path {
                    match emit_project_js(&project_files, &entry, mode, &compiler_options) {
                        Ok(javascript) => match std::fs::write(path, javascript) {
                            Ok(()) => println!("wrote {path}"),
                            Err(error) => {
                                eprintln!("error: cannot write {path}: {error}");
                                return 1;
                            }
                        },
                        Err(error) => {
                            eprintln!("error: cannot emit project JavaScript: {error}");
                            return 1;
                        }
                    }
                }
                if let Some(path) = &save_certificates_path {
                    let mut certificates = Vec::new();
                    for function in &outcome.program.functions {
                        let status = outcome
                            .report
                            .functions
                            .iter()
                            .find(|report| report.name == function.name)
                            .map(|report| report.status);
                        if status != Some(FunctionStatus::Verified) {
                            continue;
                        }
                        let issued = if let Some(cache) = &cache {
                            cache
                                .certificate_for_function_cached(function, &outcome.program, mode)
                                .map(|(certificate, _)| certificate)
                        } else {
                            issue_certificate(function, &outcome.program, mode)
                        };
                        match issued {
                            Ok(certificate) => certificates.push(certificate),
                            Err(error) => {
                                eprintln!(
                                    "error: cannot issue certificate for {}: {error}",
                                    function.name
                                );
                                return 1;
                            }
                        }
                    }
                    let program_certificate = ProgramCertificate::from_certificates(certificates);
                    match program_certificate.to_json() {
                        Ok(json) => match std::fs::write(path, json) {
                            Ok(()) => println!(
                                "wrote certificates {path} ({} functions)",
                                program_certificate.functions.len()
                            ),
                            Err(error) => {
                                eprintln!("error: cannot write {path}: {error}");
                                return 1;
                            }
                        },
                        Err(error) => {
                            eprintln!("error: cannot serialize certificates: {error}");
                            return 1;
                        }
                    }
                }
                print_cache_stats(cache.as_ref(), json_output);
                return 0;
            }
            Err(error) => {
                if error.contains("error TS") {
                    eprintln!("{error}");
                } else {
                    eprintln!("error: {error}");
                }
                return 1;
            }
        }
    }
    if let Some(certificate_path) = &replay_certificates_path {
        let file = &files[0];
        let source = match std::fs::read_to_string(file) {
            Ok(source) => source,
            Err(error) => {
                eprintln!("error: {file}: cannot read: {error}");
                return 1;
            }
        };
        let program = match compiler::with_checked_source_options(
            file,
            &source,
            &compiler_options,
            crate::lower::lower_source_file,
        ) {
            Ok(program) => program,
            Err(error) => {
                if error.contains("error TS") {
                    eprintln!("{error}");
                } else {
                    eprintln!("error: {file}: {error}");
                }
                return 1;
            }
        };
        let json = match read_certificate_file(certificate_path) {
            Ok(json) => json,
            Err(error) => {
                eprintln!("error: {certificate_path}: cannot read: {error}");
                return 1;
            }
        };
        let certificates = match ProgramCertificate::from_json(&json) {
            Ok(certificates) => certificates,
            Err(error) => {
                eprintln!("error: {certificate_path}: {error}");
                return 1;
            }
        };
        if let Err(error) = certificates.replay_all(&program, mode) {
            eprintln!("error: certificate replay failed: {error}");
            return 1;
        }
        for function in &program.functions {
            let label = function_label(function);
            if !certificates.contains(&function.name) {
                if function.trusted {
                    println!("certificate {label}: trusted (no certificate required)");
                } else {
                    println!("certificate {label}: not certified");
                }
                continue;
            }
            println!("certificate {label}: replayed");
        }
        return 0;
    }
    let mut failed = false;
    for file in &files {
        let source = match std::fs::read_to_string(file) {
            Ok(source) => source,
            Err(error) => {
                eprintln!("error: {file}: cannot read: {error}");
                failed = true;
                continue;
            }
        };
        let source_result = if let Some(cache) = &cache {
            verify_source_with_program_with_options_cached(
                file,
                &source,
                mode,
                &compiler_options,
                cache,
            )
        } else {
            verify_source_with_program_with_options(file, &source, mode, &compiler_options)
        };
        match source_result {
            Ok((program, report)) => {
                let mut quality = policy.evidence(&program, &report, json_output);
                if policy.strength {
                    crate::mutations::probe(
                        &mut quality,
                        &program,
                        &[ProjectFile { path: file.clone(), source }],
                        None,
                        &compiler_options,
                        mode,
                    );
                }
                if let Some(path) = lean_path {
                    match crate::lean::export(&program)
                        .and_then(|text| std::fs::write(path, text).map_err(|e| e.to_string()))
                    {
                        Ok(()) => eprintln!("wrote Lean 4 goals to {path} (no proof claims)"),
                        Err(error) => {
                            eprintln!("error: cannot export Lean goals: {error}");
                            failed = true;
                        }
                    }
                }
                print!(
                    "{}",
                    render_report(
                        &quality,
                        &report,
                        &program,
                        json_output,
                        list_obligations,
                        function_filter.as_deref(),
                        trusted_base_output
                    )
                );
                if let Err(e) = policy.audit(&program, &report, None, json_output, &quality) {
                    eprintln!("error: {e}");
                    return 1;
                }
                if report.has_failures() {
                    failed = true;
                    if emit_js_path.is_some() {
                        eprintln!("error: not emitting JavaScript because verification failed");
                    }
                    if save_certificates_path.is_some() {
                        eprintln!("error: not saving certificates because verification failed");
                    }
                } else {
                    if let Some(path) = &emit_js_path {
                        match emit_ts(&program) {
                            Ok(typescript) => match compiler::emit_js_with_options(
                                file,
                                &typescript,
                                &compiler_options,
                            ) {
                                Ok(javascript) => match std::fs::write(path, javascript) {
                                    Ok(()) => println!("wrote {path}"),
                                    Err(error) => {
                                        eprintln!("error: cannot write {path}: {error}");
                                        failed = true;
                                    }
                                },
                                Err(error) => {
                                    eprintln!("error: cannot emit JavaScript: {error}");
                                    failed = true;
                                }
                            },
                            Err(error) => {
                                eprintln!("error: cannot emit instrumented TypeScript: {error}");
                                failed = true;
                            }
                        }
                    }
                    if let Some(path) = &save_certificates_path {
                        let mut certificates = Vec::new();
                        let mut certificate_failed = false;
                        for function in &program.functions {
                            let status = report
                                .functions
                                .iter()
                                .find(|report| report.name == function.name)
                                .map(|report| report.status);
                            if status != Some(FunctionStatus::Verified) {
                                continue;
                            }
                            let issued = if let Some(cache) = &cache {
                                cache
                                    .certificate_for_function_cached(function, &program, mode)
                                    .map(|(certificate, _)| certificate)
                            } else {
                                issue_certificate(function, &program, mode)
                            };
                            match issued {
                                Ok(certificate) => certificates.push(certificate),
                                Err(error) => {
                                    eprintln!(
                                        "error: cannot issue certificate for {}: {error}",
                                        function.name
                                    );
                                    certificate_failed = true;
                                }
                            }
                        }
                        if certificate_failed {
                            failed = true;
                        } else {
                            let program_certificate =
                                ProgramCertificate::from_certificates(certificates);
                            match program_certificate.to_json() {
                                Ok(json) => match std::fs::write(path, json) {
                                    Ok(()) => println!(
                                        "wrote certificates {path} ({} functions)",
                                        program_certificate.functions.len()
                                    ),
                                    Err(error) => {
                                        eprintln!("error: cannot write {path}: {error}");
                                        failed = true;
                                    }
                                },
                                Err(error) => {
                                    eprintln!("error: cannot serialize certificates: {error}");
                                    failed = true;
                                }
                            }
                        }
                    }
                }
            }
            Err(error) => {
                if error.contains("error TS") {
                    eprintln!("{error}");
                } else {
                    eprintln!("error: {file}: {error}");
                }
                failed = true;
            }
        }
    }
    print_cache_stats(cache.as_ref(), json_output);
    i32::from(failed)
}
