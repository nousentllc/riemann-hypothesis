"""Reuse a dependency-closed subset from one authenticated prior build artifact.

The prior run has source/build records but no compiler-binary or external-cache
hash inventory. Identity is therefore the exact artifact, Lean release/version,
compiler flags, and dependency source manifest. It is not independent replay.
"""
import argparse
import hashlib
import json
import re
import zipfile
from pathlib import Path, PurePosixPath

OPTIONS = ["-j1", "--tstack=400000", "-DautoImplicit=false",
           "-DrelaxedAutoImplicit=false", "-DmaxSynthPendingDepth=3",
           "-Dpp.unicode.fun=true", "-DmaxHeartbeats=4000000"]
BUILDER_SHA256 = "7bcfe4f6c656949f3317548002fdce07bf347c554b47069e7d23bffede29a3af"
MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"
BAD_LOG = re.compile(r"(^|\n)[^\n]*\berror:|declaration uses ['`]sorry|sorryAx|Lean\.ofReduceBool", re.I)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def module_path(module):
    require(re.fullmatch(r"[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*", module), "invalid module name")
    return module.replace(".", "/")


def dependency_graph(source, root):
    graph = {}

    def visit(module):
        if module in graph:
            return
        path = source / (module_path(module) + ".lean")
        text = path.read_text()
        imports = set(re.findall(r"^(?:public |private |meta )?import ([A-Za-z0-9_.]+)\s*$", text, re.M))
        own = {m for m in imports if (source / (module_path(m) + ".lean")).is_file()}
        graph[module] = own
        for other in sorted(own):
            visit(other)

    visit(root)
    return graph


def seed(archive, archive_sha256, source, work, current_evidence, root="W09AnalyticAudit"):
    archive, source, work, current_evidence = map(Path, (archive, source, work, current_evidence))
    require(sha(archive.read_bytes()) == archive_sha256, "prior artifact SHA256 mismatch")
    require(not work.exists(), "seed output must be fresh")
    graph = dependency_graph(source, root)
    with zipfile.ZipFile(archive) as z:
        infos = z.infolist()
        names = [i.filename for i in infos]
        require(len(names) == len(set(names)), "duplicate ZIP path")
        require(all(not PurePosixPath(n).is_absolute() and ".." not in PurePosixPath(n).parts
                    for n in names), "unsafe ZIP path")
        require(z.testzip() is None, "prior ZIP CRC failure")
        require(sha(z.read("protocol/compat/build_provider.py")) == BUILDER_SHA256,
                "prior builder changed")
        old_version = z.read("lean-version.log")
        require(old_version == (current_evidence / "lean-version.log").read_bytes(),
                "Lean version identity mismatch")
        require(re.search(rb"version 4\.35\.0(,| |$)", old_version), "wrong Lean release")
        manifest = json.loads(z.read("lake-manifest.json"))
        require(manifest == json.loads((current_evidence / "lake-manifest.json").read_text()),
                "dependency manifest mismatch")
        mathlib = [p for p in manifest["packages"] if p["name"] == "mathlib"]
        require(len(mathlib) == 1 and mathlib[0]["rev"] == MATHLIB, "wrong Mathlib pin")
        old_graph = {m: set(ds) for m, ds in json.loads(z.read("build/graph.json")).items()}
        require(old_graph == graph, "project import graph changed")
        summary = json.loads(z.read("build/summary.json"))
        require(summary["root"] == root, "wrong prior root")
        records_list = [json.loads(line) for line in z.read("build/build.jsonl").decode().splitlines() if line]
        records = {r["module"]: r for r in records_list}
        require(len(records) == len(records_list), "duplicate prior module build record")
        inventory = {r["path"]: r["sha256"]
                     for r in json.loads(z.read("prepared-source-inventory.json"))}
        candidates, excluded = set(), {}
        for module in summary["accepted"]:
            require(module in graph and module in records, "unrecorded prior accepted module")
            r = records[module]
            require(r["exit"] == 0, "nonzero prior module exit")
            relative = module_path(module)
            src_name = relative + ".lean"
            old_source = z.read("sources/" + src_name)
            require(sha(old_source) == inventory[src_name] == r["source_sha256"],
                    "prior source/build/inventory disagreement: " + module)
            command = r["command"]
            require(command[1:-3] == OPTIONS and command[-3] == "-o"
                    and command[-1] == src_name
                    and command[-2].endswith("/build/lib/" + relative + ".olean")
                    and command[0].endswith("/leanprover--lean4---v4.35.0/bin/lean"),
                    "prior compiler command mismatch: " + module)
            log = z.read("build/logs/" + module + ".log").decode()
            require(not BAD_LOG.search(log), "rejected diagnostic in successful source: " + module)
            require("build/lib/" + relative + ".olean" in names, "missing successful object")
            if sha((source / src_name).read_bytes()) == r["source_sha256"]:
                candidates.add(module)
            else:
                excluded[module] = "source changed"
        changed = True
        while changed:
            changed = False
            for module in sorted(candidates):
                if not graph[module] <= candidates:
                    candidates.remove(module)
                    excluded[module] = "dependency not reused"
                    changed = True
        require(all(graph[m] <= candidates for m in candidates), "seed is not dependency closed")
        require(root not in candidates, "audit root must be freshly compiled")
        work.mkdir(parents=True)
        seeded = []
        for module in sorted(candidates):
            relative = module_path(module)
            primary = "build/lib/" + relative + ".olean"
            companions = [n for n in names if n == primary or n in
                          {primary + ".private", primary + ".server"}]
            outputs = []
            for name in sorted(companions):
                data = z.read(name)
                target = work / name.removeprefix("build/")
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(data)
                outputs.append({"path": name.removeprefix("build/"), "sha256": sha(data), "bytes": len(data)})
            log_name = "logs/" + module + ".log"
            (work / "logs").mkdir(exist_ok=True)
            (work / log_name).write_bytes(z.read("build/" + log_name))
            seeded.append({"module": module, "sha256": sha(z.read(primary)),
                           "source_sha256": records[module]["source_sha256"],
                           "objects": outputs, "prior_build": records[module]})
    report = {"status": "VERIFIED-BUILD-REUSE-NOT-INDEPENDENT-REPLAY",
              "prior_archive_sha256": archive_sha256,
              "compiler_identity": "Lean 4.35.0 version text, toolchain path, exact flags; prior binary hash unavailable",
              "dependency_identity": "exact lake manifest and Mathlib source pin; prior cache object inventory unavailable",
              "seeded": seeded, "rebuild": sorted(set(graph) - candidates), "excluded": excluded,
              "audit_root_fresh": True}
    (work / "seed.json").write_text(json.dumps(report, indent=2) + "\n")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("archive_sha256")
    parser.add_argument("source", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("current_evidence", type=Path)
    args = parser.parse_args()
    r = seed(args.archive, args.archive_sha256, args.source, args.work, args.current_evidence)
    print(json.dumps({"status": r["status"], "reused": len(r["seeded"]), "rebuild": r["rebuild"]}, indent=2))
