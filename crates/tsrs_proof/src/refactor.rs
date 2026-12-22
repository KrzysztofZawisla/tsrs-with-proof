//! Read-only comparison against an immutable Git commit, one checked file at a time.
use crate::{
    compiler::{ProofCompilerOptions, with_checked_source_options},
    ir::Program,
    vc::{self, FunctionStatus, Mode},
};
use serde::Serialize;
use std::{collections::BTreeSet, path::Path, process::Command};

#[derive(Serialize)]
struct Row {
    file: String,
    function: String,
    status: &'static str,
    detail: String,
}

fn git(dir: &Path, args: &[&str]) -> Result<String, String> {
    let out =
        Command::new("git").current_dir(dir).args(args).output().map_err(|e| e.to_string())?;
    if !out.status.success() {
        return Err(String::from_utf8_lossy(&out.stderr).into_owned());
    }
    String::from_utf8(out.stdout).map_err(|e| e.to_string())
}

fn compare(path: &str, old: &Program, new: &Program, mode: Mode, rows: &mut Vec<Row>) {
    let mut add = |name: &str, status, detail: String| {
        rows.push(Row { file: path.into(), function: name.into(), status, detail });
    };
    if old.functions.is_empty() {
        add("", "inconclusive", "no original functions".into());
    }
    let before = vc::verify_program(old, mode);
    let after = vc::verify_program(new, mode);
    let q = crate::analysis::Quality::measure(old, &before);
    let r = crate::analysis::Quality::measure(new, &after);
    for f in &old.functions {
        let name = &f.name;
        let Some(g) = new.functions.iter().find(|g| g.name == *name) else {
            add(name, "removed", "missing function".into());
            continue;
        };
        if f.exported != g.exported
            || f.default != g.default
            || f.verified && !g.verified
            || !crate::quality::preserves(f, g)
        {
            add(
                name,
                "contract",
                "signature, visibility or previous guarantee not preserved".into(),
            );
            continue;
        }
        if r.functions[name].axioms.iter().any(|a| !q.functions[name].axioms.contains(a)) {
            add(name, "trust", "new assumption or trusted dependency".into());
            continue;
        }
        if (f.verified
            || g.verified
            || crate::quality::meaningful(f)
            || crate::quality::meaningful(g))
            && [&before, &after].iter().any(|p| {
                !p.functions.iter().any(|e| {
                    e.name == *name
                        && e.status == FunctionStatus::Verified
                        && crate::quality::feasible(e)
                })
            })
        {
            add(name, "inconclusive", "unverified contract or infeasible domain".into());
            continue;
        }
        let one = |x: &crate::ir::Function| Program { functions: vec![x.clone()] };
        match crate::smt::compare_programs(&one(f), &one(g)) {
            Ok(_) => add(name, "equivalent", String::new()),
            Err(e) => add(
                name,
                if e.contains(": Z3 found a counterexample") {
                    "different"
                } else {
                    "inconclusive"
                },
                e,
            ),
        }
    }
    for f in &new.functions {
        if !old.functions.iter().any(|g| g.name == f.name) {
            add(&f.name, "added", "no original implementation".into());
        }
    }
}

fn audit(
    base: &str,
    opts: &ProofCompilerOptions,
    mode: Mode,
) -> Result<(String, Vec<Row>), String> {
    let root = git(Path::new("."), &["rev-parse", "--show-toplevel"])?;
    let dir = Path::new(root.trim_end_matches(['\r', '\n']));
    let hash =
        git(dir, &["rev-parse", "--verify", "--end-of-options", &format!("{base}^{{commit}}")])?;
    let id = hash.trim();
    let diff = git(dir, &["diff", "--no-ext-diff", "--no-renames", "--name-only", "-z", id, "--"])?;
    let extra = git(dir, &["ls-files", "--others", "--exclude-standard", "-z"])?;
    let files = diff
        .split_terminator('\0')
        .chain(extra.split_terminator('\0'))
        .filter(|p| matches!(p.rsplit('.').next(), Some("ts" | "tsx" | "mts" | "cts")))
        .collect::<BTreeSet<_>>();
    let mut rows = vec![];
    for path in files {
        let load = |text: &str| {
            with_checked_source_options(path, text, opts, crate::lower::lower_source_file)
        };
        let pair = (|| -> Result<_, String> {
            let file = dir.join(path);
            if !file
                .canonicalize()
                .map_err(|e| e.to_string())?
                .starts_with(dir.canonicalize().map_err(|e| e.to_string())?)
                || !file.symlink_metadata().map_err(|e| e.to_string())?.is_file()
            {
                return Err("expected regular file in repository".into());
            }
            let old = git(dir, &["cat-file", "blob", &format!("{id}:{path}")])?;
            let new = std::fs::read_to_string(file).map_err(|e| e.to_string())?;
            Ok((load(&old)?, load(&new)?))
        })();
        match pair {
            Ok((a, b)) => compare(path, &a, &b, mode, &mut rows),
            Err(detail) => rows.push(Row {
                file: path.into(),
                function: String::new(),
                status: "inconclusive",
                detail,
            }),
        }
    }
    if rows.is_empty() {
        return Err("no changed TypeScript files".into());
    }
    Ok((id.into(), rows))
}

pub fn run(base: &str, opts: &ProofCompilerOptions, mode: Mode, json: bool) -> i32 {
    let (commit, rows) = match audit(base, opts, mode) {
        Ok(pair) => pair,
        Err(e) => {
            if json {
                println!("{}", serde_json::json!({"passed":false,"error":e}));
            } else {
                eprintln!("{e}");
            }
            return 1;
        }
    };
    let passed = rows.iter().all(|r| r.status == "equivalent");
    if json {
        println!("{}", serde_json::json!({"base":commit,"passed":passed,"checks":rows}));
    } else {
        for r in rows {
            println!("{} {} {} {}", r.file, r.function, r.status, r.detail);
        }
    }
    i32::from(!passed)
}
