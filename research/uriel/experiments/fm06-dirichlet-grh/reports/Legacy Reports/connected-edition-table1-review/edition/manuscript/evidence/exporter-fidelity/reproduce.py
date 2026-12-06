"""Audit the saved runs, check their bytes with both kernels, or regenerate them from source."""
import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
RESULTS = HERE / "results"
FIELDS = ("declarations", "fields", "structurally_different_fields", "declarations_affected")
ROOTS = ("forward", "galois", "prime")
PATCHES = ("stock", "noMData_only", "visited_only", "patched")
DEMO = ("forward", "reverse", "alone_addExplicit", "alone_addImplicit", "alone_reflX",
        "alone_reflY", "alone_idInst", "alone_idDefault")
KINDS = {f"{mode}_{case}" for mode in ("stock", "patched") for case in (*DEMO, "galois", "prime")}
KINDS.update(f"{mode}_only_{case}" for mode in ("noMData", "visited") for case in ROOTS)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load(path):
    return json.loads(path.read_text())


def run(argv, cwd=None, env=None):
    result = subprocess.run(argv, cwd=cwd, env=env, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    if result.returncode:
        raise RuntimeError(f"{argv[0]} returned {result.returncode}: {result.stdout[-1200:]}")
    return result.stdout


def normalize_receipts(directory):
    rows = {}
    for item in load(directory / "replay.json")["cases"]:
        if item["stock_lean"]["exit"] or item["verified_con_ron"]["exit"] or not item["submitted_hash_match"]:
            raise ValueError("Recorded exit or submitted digest differs")
        rows[f"{item['exporter']}_{item['case']}"] = (
            item["sha256"], item["bytes"], tuple(item[k] for k in FIELDS), item.get("root_fields_changed"),
            (item["stock_lean"]["message"], item["verified_con_ron"]["message"]))
    for item in load(directory / "ablation.json"):
        rows[f"{item['structural_key']}_only_{item['root']}"] = (
            item["sha256"], item["bytes"], tuple(int(item["summary"][k]) for k in FIELDS),
            None, tuple(item["checkers"]))
    if set(rows) != KINDS or len(load(directory / "replay.json")["cases"]) != 20 or len(load(directory / "ablation.json")) != 6:
        raise ValueError("Unexpected experiment inventory")
    return rows


def accepted(messages):
    return (messages[0].strip() == "Lean default kernel accepts the solution"
            and re.search(r"^con-ron: accepted \d+ declarations \(--verified\)$", messages[1], re.M))


def report(lean_bin=None):
    rows = normalize_receipts(RESULTS)
    submitted = {}
    for category in ("demo", "mathlib"):
        for line in (HERE / "submitted" / f"{category}-exports.sha256").read_text().splitlines():
            digest, name = line.split("  ", 1)
            stem = Path(name).stem
            if category == "mathlib":
                case, mode = stem.split("_")
                stem = f"{mode}_{case}"
            submitted[stem] = digest
    expected_baseline = {n for n in KINDS if "_only_" not in n}
    if set(submitted) != expected_baseline:
        raise ValueError("Submitted digest inventory is incomplete")
    for name, (digest, size, counts, root_differences, messages) in sorted(rows.items()):
        stream = RESULTS / f"{name}.ndjson"
        if stream.stat().st_size != size or sha(stream) != digest or not accepted(messages):
            raise ValueError(f"Stream or recorded checker evidence differs for {name}")
        if name in submitted and digest != submitted[name]:
            raise ValueError(f"Comparison with submitted digest failed for {name}")
        lines = (RESULTS / f"{name}.roundtrip.tsv").read_text().splitlines()
        expected_summary = "SUMMARY\t" + "\t".join(f"{key}={value}" for key, value in zip(FIELDS,counts))
        mismatches = [line.split("\t") for line in lines[:-1]]
        if (lines[-1] != expected_summary or len(mismatches) != counts[2] or
            len({m[0] for m in mismatches}) != counts[3] or
            any(len(m) != 4 or m[2:] != ["eqv=true", "equal=false"] for m in mismatches)):
            raise ValueError(f"Field inventory differs for {name}")
        if name in ("visited_only_galois","visited_only_prime") and [m[:2] for m in mismatches] != [["Bool.noConfusionType","value"]]:
            raise ValueError("The isolated residual is different")
        if lean_bin:
            verdicts = (run([lean_bin/"leanchecker", "--from-export", stream]),
                        run([lean_bin/"con-ron", "--verified", "--jobs=1", stream]))
            if not accepted(verdicts):
                raise ValueError(f"No affirmative checker verdict for {name}")
    return {"output_runs":len(rows), "distinct_stream_digests":len({r[0] for r in rows.values()}),
            "matching_submitted_digests":len(submitted), "archived_kernel_verdicts":2*len(rows),
            "fresh_kernel_verdicts_on_archived_streams":2*len(rows) if lean_bin else 0,
            "root_fields_changed_demo_forward_reverse":
                {k:rows[k][3] for k in ("stock_forward","stock_reverse","patched_forward","patched_reverse")},
            "differing_fields_by_cache":{case:{mode:rows[f"{mode}_{case}"][2][2] for mode in PATCHES} for case in ROOTS},
            "index_only_shared_residual":"Bool.noConfusionType.value"}


def regenerate(lean_bin, math_project):
    pins = load(HERE / "provenance.json")
    if pins["lean_commit"] not in run([lean_bin/"lean","--version"]):
        raise ValueError("The Lean toolchain differs from the pinned commit")
    deps = math_project / ".lake/packages/mathlib"
    mathlib = deps if deps.is_dir() else math_project
    if run(["git","-C",mathlib,"rev-parse","HEAD"]).strip() != pins["mathlib_commit"]:
        raise ValueError("The Mathlib checkout differs from the pinned commit")
    stock = lean_bin.parent / "src/lean/LeanExport/Basic.lean"
    if sha(stock) != pins["toolchain_source_sha256"]:
        raise ValueError("Exporter source differs from the recorded bytes")
    env = dict(os.environ, PATH=str(lean_bin)+os.pathsep+os.environ["PATH"])
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        rebuilt = root / "replay"
        shutil.copytree(HERE/"project", rebuilt)
        shutil.copytree(HERE/"project", root/"submission/project")
        run(["patch","-s","-o",root/"from-patch.lean",stock,
             HERE/"patch/lean4-src-LeanExport-Basic.lean.patch"])
        if sha(root/"from-patch.lean") != pins["patched_source_sha256"] or (root/"from-patch.lean").read_bytes() != (rebuilt/"PatchedExport/Basic.lean").read_bytes():
            raise ValueError("Applying the supplied patch produced a different exporter")
        demo = root / "submission/results/demo"
        math = root / "submission/results/mathlib"
        demo.mkdir(parents=True)
        math.mkdir(parents=True)
        for case in DEMO:
            for mode in ("stock","patched"):
                name = f"{mode}_{case}.ndjson"
                shutil.copyfile(RESULTS/name, demo/name)
        shutil.copyfile(HERE/"submitted/demo-summary.tsv",demo/"summary.tsv")
        shutil.copyfile(HERE/"submitted/ground-truth.tsv",demo/"ground_truth.tsv")
        shutil.copyfile(HERE/"submitted/mathlib-exports.sha256",math/"exports.sha256")
        run([lean_bin/"lake","build","Demo","patched-leanexport","ground-truth","roundtrip"],rebuilt,env)
        for name in ("recheck.py","ablation.py"):
            shutil.copyfile(HERE/name,root/name)
            run([sys.executable,"-E","-B",root/name,lean_bin,math_project],root,env)
        fresh = root / "results"
        reference = normalize_receipts(RESULTS)
        observed = normalize_receipts(fresh)
        for name in sorted(KINDS):
            if observed[name][:4] != reference[name][:4] or not accepted(observed[name][4]):
                raise ValueError(f"Regenerated stream or checker disposition differs for {name}")
            if (fresh/f"{name}.roundtrip.tsv").read_bytes() != (RESULTS/f"{name}.roundtrip.tsv").read_bytes():
                raise ValueError(f"Regenerated field-by-field comparison differs for {name}")
    return {"streams_matching_archived_sha256":len(KINDS), "field_reports_matching":len(KINDS),
            "fresh_kernel_verdicts_on_regenerated_streams":2*len(KINDS)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-bin", type=Path, help="Lean 4.36.0 bin directory; replay both kernels")
    parser.add_argument("--math-project",type=Path,help="Lake environment with pinned compiled Mathlib; regenerate all cases")
    args=parser.parse_args()
    if args.math_project and not args.lean_bin:
        parser.error("--math-project requires --lean-bin")
    lean_bin=args.lean_bin.resolve() if args.lean_bin else None
    result=report(lean_bin)
    if args.math_project:
        result["source_regeneration"]=regenerate(lean_bin,args.math_project.resolve())
    print(json.dumps(result,indent=2))


if __name__=="__main__":
    main()
