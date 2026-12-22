//! Read-only comparison against an immutable Git commit or linked project snapshot.
use crate::{
    compiler::{ProofCompilerOptions, with_checked_source_options},
    ir::Program,
    vc::{self, FunctionStatus, Mode},
};
use serde::Serialize;
use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
    process::Command,
};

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
        let file = old
            .functions
            .iter()
            .chain(&new.functions)
            .find(|f| f.name == name)
            .and_then(|f| f.module_path.as_deref())
            .unwrap_or(path);
        rows.push(Row { file: file.into(), function: name.into(), status, detail });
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
        let caller = f.module_path.is_some() && !vc::collect_calls(&f.body).is_empty();
        if (caller
            || f.verified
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
        // Identical lowered callers are congruent only under the joint result
        // for their callees. Never use serialized identity for skipped SMT data.
        if caller
            && !f.trusted
            && !g.trusted
            && f.collection_query.is_none()
            && g.collection_query.is_none()
            && crate::cache::semantic(f) == crate::cache::semantic(g)
        {
            add(name, "dependent", "unchanged caller, conditional on linked dependencies".into());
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

type Project<'a> = Option<(&'a str, &'a [String])>;
type Audit = (String, Option<String>, Vec<Row>);

fn snapshot(
    dir: &Path,
    id: &str,
    prefix: &str,
    paths: &[String],
) -> Result<Vec<crate::verify::ProjectFile>, String> {
    use crate::verify::ProjectFile;
    let tree = if prefix.is_empty() { id.to_owned() } else { format!("{id}:{prefix}") };
    let listing = git(dir, &["ls-tree", "-rz", &tree])?;
    let mut blobs = BTreeMap::new();
    for record in listing.split_terminator('\0') {
        let (meta, name) = record.split_once('\t').ok_or("invalid Git tree")?;
        let mut fields = meta.split_whitespace();
        if matches!(fields.next(), Some("100644" | "100755")) && fields.next() == Some("blob") {
            blobs.insert(name, fields.next().ok_or("invalid blob")?);
        }
    }
    let load = |name: &str| {
        let oid = blobs.get(name).ok_or_else(|| format!("missing regular file {name} in {id}"))?;
        git(dir, &["cat-file", "blob", oid])
    };
    let mut files = vec![];
    for path in paths {
        files.push(ProjectFile { source: load(path)?, path: path.clone() });
    }
    crate::lower::discover_from(&mut files, |p| blobs.contains_key(p), load)?;
    Ok(files)
}

fn linked(
    dir: &Path,
    id: &str,
    head: Option<&str>,
    root: &str,
    inputs: &[String],
    opts: &ProofCompilerOptions,
    mode: Mode,
) -> Result<Vec<Row>, String> {
    use crate::verify::ProjectFile;
    // Resolve revision-only paths against Git's own cwd spelling. A Windows
    // checkout may also be visible via a differently cased sandbox alias.
    let cwd = git(Path::new("."), &["rev-parse", "--show-prefix"])?;
    let checkout = dir.join(cwd.trim_end_matches(['\r', '\n']));
    let canonical = |p: &Path| {
        let resolved =
            if head.is_some() { std::path::absolute(checkout.join(p)) } else { p.canonicalize() };
        resolved.map_err(|e| format!("{}: {e}", p.display()))
    };
    let relative = |p: &Path, base: &Path| {
        canonical(p)?
            .strip_prefix(base)
            .map_err(|_| format!("{} outside root", p.display()))?
            .to_str()
            .map(|s| s.replace('\\', "/"))
            .ok_or_else(|| "non-UTF8 path".to_owned())
    };
    let root = canonical(Path::new(root))?;
    let prefix = relative(&root, &canonical(dir)?)?;
    let paths =
        inputs.iter().map(|p| relative(Path::new(p), &root)).collect::<Result<Vec<_>, _>>()?;
    let old = snapshot(dir, id, &prefix, &paths)?;
    let new = if let Some(rev) = head {
        snapshot(dir, rev, &prefix, &paths)?
    } else {
        let mut files = vec![];
        for path in paths {
            files.push(ProjectFile {
                source: std::fs::read_to_string(root.join(&path)).map_err(|e| e.to_string())?,
                path,
            });
        }
        crate::lower::discover(&root, &mut files)?;
        files
    };
    let entry = old[0].path.clone();
    let lower = |files: Vec<ProjectFile>| {
        let sources = files.into_iter().map(|f| (f.path, f.source)).collect::<Vec<_>>();
        crate::compiler::with_checked_project_sources(&sources, &entry, opts, |s| {
            crate::lower::lower_module_project(s, &entry)
        })
    };
    let (a, exports) = lower(old).map_err(|e| format!("base: {e}"))?;
    let (b, current) = lower(new).map_err(|e| format!("candidate: {e}"))?;
    let mut rows = vec![];
    if exports != current {
        rows.push(Row {
            file: entry.clone(),
            function: String::new(),
            status: "contract",
            detail: "entry export bindings changed".into(),
        });
    }
    compare(&entry, &a, &b, mode, &mut rows);
    Ok(rows)
}

fn audit(
    base: &str,
    head: Option<&str>,
    opts: &ProofCompilerOptions,
    mode: Mode,
    project: Project<'_>,
) -> Result<Audit, String> {
    let root = git(Path::new("."), &["rev-parse", "--show-toplevel"])?;
    let dir = Path::new(root.trim_end_matches(['\r', '\n']));
    let hash =
        git(dir, &["rev-parse", "--verify", "--end-of-options", &format!("{base}^{{commit}}")])?;
    let id = hash.trim();
    if let Some((root, inputs)) = project {
        let target = head
            .map(|rev| {
                git(
                    dir,
                    &["rev-parse", "--verify", "--end-of-options", &format!("{rev}^{{commit}}")],
                )
            })
            .transpose()?
            .map(|s| s.trim().to_owned());
        let rows = linked(dir, id, target.as_deref(), root, inputs, opts, mode)?;
        return Ok((id.into(), target, rows));
    }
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
    Ok((id.into(), None, rows))
}

pub fn run(
    base: &str,
    head: Option<&str>,
    opts: &ProofCompilerOptions,
    mode: Mode,
    json: bool,
    project: Project<'_>,
) -> i32 {
    let (commit, target, rows) = match audit(base, head, opts, mode, project) {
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
    let passed = rows
        .iter()
        .all(|r| r.status == "equivalent" || (project.is_some() && r.status == "dependent"));
    if json {
        println!(
            "{}",
            serde_json::json!({"base":commit,"head":target,"passed":passed,"checks":rows})
        );
    } else {
        for r in rows {
            println!("{} {} {} {}", r.file, r.function, r.status, r.detail);
        }
    }
    i32::from(!passed)
}
