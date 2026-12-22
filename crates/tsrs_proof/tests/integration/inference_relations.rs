use tsrs_proof::vc::Mode;
use tsrs_proof::verify::verify_source;

#[test]
fn conditional_terms_in_arithmetic_are_projected() {
    if std::env::var_os("TSRS_PROOF_Z3").is_none() {
        return;
    }
    let src = "// @nonlinear\nexport function f(x:number, a:boolean, b:boolean):number { return (a ? (b ? x : 2) : 3) * (b ? 5 : 6); }";
    let result = verify_source("nested.ts", src, Mode::Strict).unwrap();
    let formula = result.functions[0]
        .warnings
        .iter()
        .filter_map(|s| s.strip_prefix("inferred and checked @ensures "))
        .find(|s| s.contains("old(a)") && s.contains("old(b)") && s.contains("old(x)"))
        .unwrap_or_else(|| panic!("{result:?}"));
    let annotated = src.replace("export", &format!("// @ensures {formula}\nexport"));
    assert!(!verify_source("nested.ts", &annotated, Mode::Strict).unwrap().has_failures());
    assert!(
        verify_source("nested.ts", &annotated.replace("5 : 6", "5 : 7"), Mode::Strict)
            .unwrap()
            .has_failures()
    );
}

#[test]
fn scalar_relations_round_trip_and_reject_a_changed_return() {
    if std::env::var_os("TSRS_PROOF_Z3").is_none() {
        return;
    }
    let source = include_str!("../fixtures/inference-relations.ts");
    let report = verify_source("relations.ts", source, Mode::Strict).unwrap();
    assert!(!report.has_failures(), "{report:?}");
    assert_eq!(report.functions.len(), 6);
    let mut annotated = source.to_owned();
    for function in report.functions {
        let label = function
            .warnings
            .iter()
            .filter_map(|s| s.strip_prefix("inferred and checked @ensures "))
            .find(|text| text.starts_with('('))
            .unwrap_or_else(|| panic!("missing symbolic relation for {}", function.name));
        match function.name.as_str() {
            "affine" => {
                assert!(label.contains("old(y) * 3"));
                assert!(!label.contains("offset"));
            }
            "choose" => {
                assert!(label.contains("old(skip)"));
                assert!(label.contains(" || "));
            }
            "combine" => assert!(label.contains("<=>")),
            "divide" | "copyNumber" => {
                assert!(label.contains("result != result"));
                assert!(label.contains("1 / result"));
            }
            "conditional" => assert!(label.contains("old(flip)")),
            other => panic!("unexpected function {other}"),
        }
        let head = format!("export function {}(", function.name);
        annotated = annotated.replace(&head, &format!("// @ensures {label}\n{head}"));
    }
    let replay = verify_source("relations.ts", &annotated, Mode::Strict).unwrap();
    assert!(!replay.has_failures(), "{replay:?}");
    // Adding positive zero changes -0 into +0 in JS. The inferred
    // comparison must catch this even though -0 == 0.
    let changed = annotated
        .replace("return x * 2;", "return x * 3;")
        .replace("return value;", "return value + 0;");
    let failed = verify_source("relations.ts", &changed, Mode::Strict).unwrap();
    for changed in ["affine", "copyNumber"] {
        assert!(
            failed
                .functions
                .iter()
                .find(|f| f.name == changed)
                .unwrap()
                .errors
                .iter()
                .any(|e| e.contains("counterexample")),
            "{failed:?}"
        );
    }
}
