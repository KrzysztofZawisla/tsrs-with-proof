//! The `tsrs --proof` command.

use crate::compiler;
use crate::compiler::ProofCompilerOptions;
use crate::js::emit_ts;
use crate::vc::{FunctionStatus, Mode, ProgramCertificate, certificate_for_function};
use crate::verify::{
    ProjectFile, emit_project_js, format_report, verify_project_outcome,
    verify_source_with_program_with_options,
};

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

const USAGE: &str = "\
usage: tsrs --proof [--proof-mode gradual|strict|off] [--proof-emit-js <out.js>]
                   [--proof-strict|--proof-no-strict] [--proof-target <target>]
                   [--proof-module <module>] [--proof-lib <lib,...>]
                   [--proof-file-path <relative.ts>]
                   [--proof-project-root <dir>]
                   [--proof-save-certificates <file.json>]
                   [--proof-replay-certificates <file.json>] <file.ts>...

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
";

/// Run the proof command and return a process exit code.
pub fn run(args: &[String]) -> i32 {
    let mut mode = Mode::Gradual;
    let mut emit_js_path: Option<String> = None;
    let mut save_certificates_path: Option<String> = None;
    let mut replay_certificates_path: Option<String> = None;
    let mut files = Vec::new();
    let mut compiler_options = ProofCompilerOptions::default();
    let mut file_path_set = false;
    let mut project_root: Option<String> = None;
    let mut index = 0;
    while index < args.len() {
        let argument = &args[index];
        if argument == "--proof-help" || argument == "-h" || argument == "--help" {
            print!("{USAGE}");
            return 0;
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
        if argument.starts_with('-') {
            eprintln!("error: unknown proof option {argument:?}");
            return 1;
        }
        files.push(argument.clone());
        index += 1;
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
        match verify_project_outcome(&project_files, &entry, mode, &compiler_options) {
            Ok(outcome) => {
                print!("{}", format_report(&outcome.report));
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
                        match certificate_for_function(function, &outcome.program, mode) {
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
        match verify_source_with_program_with_options(file, &source, mode, &compiler_options) {
            Ok((program, report)) => {
                print!("{}", format_report(&report));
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
                            match certificate_for_function(function, &program, mode) {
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
    i32::from(failed)
}
