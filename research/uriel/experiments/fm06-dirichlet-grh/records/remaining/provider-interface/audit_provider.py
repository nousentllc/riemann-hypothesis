"""Audit the provider preflight, the formal interface, and any completed ancillary replays."""
from hashlib import file_digest
import json
from pathlib import Path
import re

STANDARD = {"Classical.choice", "Quot.sound", "propext"}
MAIN = "Main"
CLASS = "Development.AbelianVarietyTheory.Proofs.HomogeneousIdeals.DedekindZetaEqSumRealEisenstein"
CLASS_TARGETS = {"GlobalTheory.LFunction_one_and_mean_log_eta", "GlobalTheory.exists_isIdealClassPoint"}


def load(path):
    return json.loads(path.read_text())


def transcript(folder, key, exit_code=0):
    data, log = load(folder / (key + ".json")), folder / (key + ".log")
    with log.open("rb") as stream:
        assert file_digest(stream, "sha256").hexdigest() == data["log_sha256"], key
    assert data["exit"] == exit_code, key
    return data, log.read_text()


def check_export(folder, roots, support=()):
    result = load(folder / "result.json")
    export, _ = transcript(folder, "export")
    lc, left = transcript(folder, "leanchecker")
    cr, right = transcript(folder, "conron")
    assert export["command"][0] == "leanexport" and export["command"][2] == "--"
    assert set(export["command"][3:]) == roots and set(result["roots"]) == roots | set(support)
    assert all(a["proof_id"] > 0 and a["type_id"] > 0 for a in result["roots"].values())
    assert export["stream_sha256"] == result["sha256"] and export["stream_bytes"] == result["bytes"]
    assert lc["command"][0:2] == ["leanchecker", "--from-export"] and cr["command"][0:2] == ["con-ron", "--verified"]
    assert lc["command"][-1] == cr["command"][-1] and "kernel accepts" in left
    actual = re.search(r"^con-ron: accepted (\d+) declarations \(--verified\)$", right, re.M)
    assert actual and int(actual[1]) == result["declarations"]
    assert set(result["axiom_declarations"]) == STANDARD
    assert result["lean"] == lc["wall_seconds"] and result["conron"] == cr["wall_seconds"]
    return {k: result[k] for k in ("bytes", "sha256", "lean", "conron", "declarations")}


def audit(folder):
    graph = load(folder / "provider-import-closure.json")
    cache = load(folder / "provider-input-inventory.json")
    assert graph["provider_revision"] == cache["provider_revision"] == "507a75d91d131d627b380df4e32f6e9fb21dd067"
    assert cache["matched_cache_modules"] == graph["union"]["modules"] == 149395
    assert graph["checked_git_blobs"] == cache["git_lean_sources"] == 149396
    assert set(cache["wrapper_import_archives"]) == {MAIN,CLASS} and cache["unlisted_sources"] == ["Challenge"]
    assert graph["roots"][MAIN] == graph["union"] and graph["class_number_only"] == 0
    assert graph["roots"][CLASS]["modules"] == graph["intersection"] == 6
    results = {"provider_revision": graph["provider_revision"], "provider_imports": graph["union"]["modules"],
               "cache_modules": cache["matched_cache_modules"], "class_imports": graph["intersection"]}
    e = folder / "evidence"
    if (e/"premise/result.json").is_file():
        r = {"FM06.ProviderPremise.same","FM06.ProviderPremise.transport"}
        results["premise_identity"] = check_export(e/"premise", r)
        _, text = transcript(e/"premise","ProviderPremise")
        assert all(name in text for name in r)
        _, negative = transcript(e/"premise","changed-threshold",1)
        assert "Type mismatch" in negative and "pastOne" in negative and "rfl" in negative
    if (e/"class-import/result.json").is_file():
        results["class_import"] = check_export(e/"class-import", CLASS_TARGETS)
        _, text = transcript(e/"class-import", "build")
        assert "Build completed successfully" in text and all("Built " + n in text for n in [CLASS])
        inputs = load(e/"class-import/inputs.json")
        assert sum(n.endswith(".lean") for n in inputs["sources"]) == graph["intersection"]
    if (e/"class-bridge/result.json").is_file():
        results["isolated_class_formula"] = check_export(e/"class-bridge", {"classNumberFormula"}, CLASS_TARGETS)
        _, log = transcript(e/"class-bridge", "bridge")
        assert "classNumberFormula : LLS.ClassNumberFormula" in log
    if (e/"lls/native-prerequisites.json").is_file():
        run, text=transcript(e/"lls","native-prerequisites")
        assert run["command"][2:]==[f"+LLS.Compute.C114_{i}:olean" for i in range(16)]
        assert set(map(int,re.findall(r"Built LLS\.Compute\.C114_(\d+) ",text)))==set(range(4,16))
        assert "Build completed successfully (22 jobs)." in text
        results["lls_native_prerequisites"]=dict(targets=16,newly_built=12,reused=4,
                    wall_seconds=run["wall_seconds"],core_seconds=run["core_seconds"])
    if (e/"lls/umbrella-result.json").is_file():
        row = load(e/"lls/umbrella-result.json")
        measurement, build_log = transcript(e/"lls", "umbrella")
        verify, _ = transcript(e/"lls", "umbrella-verify")
        assert measurement["command"] == ["lake", "build", "+LLS:olean"]
        assert verify["command"] == ["lake", "build", "--no-build", "+LLS:olean"]
        assert "Built LLS (" in build_log and row["object_bytes"] > 0
        assert row["build"] == measurement and row["after_exit"] == 0 and row["source_files_checked_before_and_after"] == 151
        results["lls_umbrella_import"] = {k:row[k] for k in ("target", "object_bytes", "object_sha256", "after_exit")}
        results["lls_umbrella_import"].update(wall_seconds=measurement["wall_seconds"],
            core_seconds=measurement["core_seconds"], verify_seconds=verify["wall_seconds"],
            source_files=row["source_files_checked_before_and_after"])
    probe_scope = {}
    for case in ("preflight","strip","conclusion","postbuild"):
        path=e/"wrapper"/case/"probe-result.json"
        if path.is_file():
            d=load(path)
            assert d["exit"] == 1 and d["main_archive_sha256"] == cache["wrapper_import_archives"]["Main"]["sha256"]
            assert d["wrapper_sha256"] == "d0455ece9203cc5f868669a53d47302a2b2dbb8f376758f36ce3473f17920693"
            assert d["manifest_matches"] >= 1 and re.fullmatch("[0-9a-f]{64}", d["raw_diagnostic_sha256"])
            diagnostic=(path.parent/"diagnostic.txt").read_text()
            assert d["missing_name"] in diagnostic and "error:" in diagnostic and "/Users/" not in diagnostic
            if case == "postbuild":
                assert d["lls_object_sha256"] == results["lls_umbrella_import"]["object_sha256"]
                earlier = load(e/"wrapper"/"conclusion"/"probe-result.json")
                assert d["restored_inputs"] == earlier["restored_inputs"] and d["missing_name"] == earlier["missing_name"]
            probe_scope[case]=d["missing_name"]
    if probe_scope:
        results["wrapper_first_missing"]=probe_scope
    if (e/"wrapper/proof-edges.json").is_file():
        trace=load(e/"wrapper/proof-edges.json")
        with (folder/"ReadProofEdges.lean").open("rb") as reader:
            assert file_digest(reader,"sha256").hexdigest()==trace["reader_sha256"]
        assert trace["provider_revision"]==graph["provider_revision"]
        assert trace["closure_counts"]["Main"]["module_list_sha256"]==graph["roots"]["Main"]["module_list_sha256"]
        main,child,helper=trace["proof_edges"]
        bodies=[next(v for v in entry["rows"] if v["theorem_body"]) for entry in (main,child,helper)]
        assert bodies[0]["target"]=="LFunction_ne_zero_of_half_lt_re"
        assert bodies[0]["proof_constants"]==[bodies[1]["target"]] and bodies[2]["target"] in bodies[1]["proof_constants"]
        assert trace["closure_counts"][child["module"]]["modules"]==149390
        branch=trace["closure_counts"][probe_scope["conclusion"]]["modules"]
        results["provider_direct_dependency"]={"target":bodies[0]["target"],"body":bodies[0]["proof_constants"][0],
                                               "declaring_module":child["module"],"source_closure":149390,
                                               "first_missing_branch_modules":branch}
    return results


if __name__ == "__main__":
    print(json.dumps(audit(Path(__file__).resolve().parent), indent=2))
