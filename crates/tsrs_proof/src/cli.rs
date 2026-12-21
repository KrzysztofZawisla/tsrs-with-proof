//! The `tsrs --proof` command.

use crate::js::emit_js;
use crate::vc::Mode;
use crate::verify::{format_report, verify_source_with_program};

const USAGE: &str = "\
usage: tsrs --proof [--proof-mode gradual|strict|off] [--proof-emit-js <out.js>] <file.ts>...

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

--proof-emit-js writes JavaScript with runtime contract checks for the
verified subset.  It expects exactly one input file.
";

/// Run the proof command and return a process exit code.
pub fn run(args: &[String]) -> i32 {
    let mut mode = Mode::Gradual;
    let mut emit_js_path: Option<String> = None;
    let mut files = Vec::new();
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
    if emit_js_path.is_some() && files.len() != 1 {
        eprintln!("error: --proof-emit-js expects exactly one input file");
        return 1;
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
        match verify_source_with_program(file, &source, mode) {
            Ok((program, report)) => {
                print!("{}", format_report(&report));
                if report.has_failures() {
                    failed = true;
                }
                if let Some(path) = &emit_js_path {
                    match emit_js(&program) {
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
                    }
                }
            }
            Err(error) => {
                eprintln!("error: {file}: {error}");
                failed = true;
            }
        }
    }
    i32::from(failed)
}
