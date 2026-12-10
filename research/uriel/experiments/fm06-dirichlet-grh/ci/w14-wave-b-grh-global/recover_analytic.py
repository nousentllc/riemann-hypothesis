#!/usr/bin/env python3
"""Recover an accepted analytic closure and expose only its upstream objects."""
import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import stat
import subprocess
import zipfile

from recover_accepted import OBJECTS, require, sha, validate_verdict

REPOSITORY = "nousentllc/riemann-hypothesis"
ANALYTIC_ROOTS = {
    "FM06.W09.MiddleArithmetic.conductorLogBudget",
    "FM06.W09.MiddleArithmetic.conductorSaving",
    "FM06.W09.MiddleArithmetic.obstructionCostLogBudget",
    "FM06.W09.LLSAdapter.llsOutsideOfTheorem11",
    "LLS.Thm11.leastPrimeOutsideSubgroup_of_GRH",
    "FM06.W09.LLSAdapter.llsOutsideOfGRH",
}
SOURCE_HASHES = {
    "W09LLSStatementAdapter.lean": "a6fdcbe8862d11610c0366bf7d189c8a2508912d94aa9c43716bf78fbc836a96",
    "W09LLSFromGRH.lean": "993f6171e3f06aa2d4a461aab43e11680c1fe02dbd2b3e2e4c36c1b419e4a3d8",
}
SHARED = ("W09Elementary.olean", "W09CoefficientLower.olean", "W09GlobalEnvelope.olean")
UPSTREAM_PREFIXES = {"LLS", "Erdos985", "Robin", "Ankeny", "Vendor"}
COMPANION_SUFFIXES = {".olean", ".olean.private", ".olean.server", ".olean.sig", ".ir"}


def read_json(path):
    return json.loads(Path(path).read_text())


def validate_pin(pin):
    require(pin.get("status") == "PASS", "analytic gate must have terminal acceptance")
    require(pin.get("repository") == REPOSITORY and pin.get("attempt") == 1, "analytic run scope")
    require(isinstance(pin.get("run"), int) and isinstance(pin.get("artifact"), int), "pinned run/artifact IDs")
    require(isinstance(pin.get("artifact_size"), int) and pin["artifact_size"] > 0, "pinned artifact bytes")
    require(re.fullmatch(r"[0-9a-f]{40}", pin.get("source_commit", "")) is not None, "pinned source commit")
    require(re.fullmatch(r"[0-9a-f]{64}", pin.get("artifact_sha256", "")) is not None, "pinned artifact digest")
    require(pin.get("workflow") == ".github/workflows/fm06-w09-analytic-connections.yml", "analytic workflow")
    require(pin.get("artifact_name") == f"fm06-w09-analytic-connections-{pin['run']}-1", "analytic artifact name")


def download(pin, destination):
    require(os.environ["GITHUB_REPOSITORY"] == REPOSITORY, "current repository")

    def api(path):
        return json.loads(subprocess.check_output(["gh", "api", "repos/" + REPOSITORY + "/" + path]))

    run = api(f"actions/runs/{pin['run']}/attempts/1")
    require(run["id"] == pin["run"] and run["run_attempt"] == 1
            and run["head_sha"] == pin["source_commit"] and run["status"] == "completed"
            and run["conclusion"] == "success" and run["path"] == pin["workflow"]
            and run["head_repository"]["full_name"] == REPOSITORY, "accepted analytic run identity")
    artifact = api(f"actions/artifacts/{pin['artifact']}")
    require(artifact["id"] == pin["artifact"] and artifact["size_in_bytes"] == pin["artifact_size"]
            and artifact["digest"] == "sha256:" + pin["artifact_sha256"] and not artifact["expired"]
            and artifact["name"] == pin["artifact_name"]
            and artifact["workflow_run"]["id"] == pin["run"]
            and artifact["workflow_run"]["head_sha"] == pin["source_commit"], "accepted analytic artifact identity")
    headers = f"Authorization: Bearer {os.environ['GH_TOKEN']}\nAccept: application/vnd.github+json\n"
    subprocess.run(["curl", "--retry", "3", "--fail", "--silent", "--show-error", "--location",
                    "--header", "@-", "--output", str(destination),
                    f"https://api.github.com/repos/{REPOSITORY}/actions/artifacts/{pin['artifact']}/zip"],
                   input=headers.encode(), check=True)
    destination.with_suffix(".metadata.json").write_text(json.dumps({"run": run, "artifact": artifact}, indent=2) + "\n")


def unpack(archive, destination, pin):
    require(archive.stat().st_size == pin["artifact_size"]
            and sha(archive) == pin["artifact_sha256"], "analytic archive exact bytes")
    require(not destination.exists(), "new analytic extraction directory required")
    with zipfile.ZipFile(archive) as bundle:
        names = bundle.namelist()
        require(len(names) == len(set(names)), "duplicate analytic ZIP member")
        for item in bundle.infolist():
            path = PurePosixPath(item.filename)
            require(not path.is_absolute() and ".." not in path.parts
                    and "\\" not in item.filename and not stat.S_ISLNK(item.external_attr >> 16),
                    "unsafe analytic ZIP member")
        files = {item.filename for item in bundle.infolist() if not item.is_dir()}
        manifest = {}
        for line in bundle.read("SHA256SUMS").decode().splitlines():
            match = re.fullmatch(r"([0-9a-f]{64})  (?:\./)?(.+)", line)
            require(match is not None and match[2] not in manifest, "analytic manifest syntax")
            manifest[match[2]] = match[1]
        unlisted_manifests = {name for name in files if PurePosixPath(name).name == "SHA256SUMS"}
        require(set(manifest) <= files and files - set(manifest) == unlisted_manifests,
                "analytic manifest completeness")
        for name in files:
            with bundle.open(name) as source:
                digest = hashlib.file_digest(source, "sha256").hexdigest()
            if name in manifest:
                require(digest == manifest[name], "analytic member digest " + name)
        destination.mkdir(parents=True)
        bundle.extractall(destination)
    return len(manifest)


def upstream_closure(graph):
    selected = set()

    def visit(module):
        require(module in graph, "module absent from analytic graph: " + module)
        if module in selected:
            return
        require(module == "NonvanishingCompat" or module.split(".")[0] in UPSTREAM_PREFIXES,
                "local/provider dependency in isolated upstream closure: " + module)
        selected.add(module)
        for dependency in graph[module]:
            visit(dependency)

    for root in ("LLS.Thm11.Main", "LLS.Statement"):
        visit(root)
    require(len(selected) == 140, "exact accepted upstream closure size")
    return selected


def isolate(analytic, destination):
    require(not destination.exists(), "isolated upstream directory must be new")
    graph = read_json(analytic / "build/graph.json")
    selected = upstream_closure(graph)
    files = {}
    for module in sorted(selected):
        module_path = Path(*module.split("."))
        source = analytic / "sources" / module_path.with_suffix(".lean")
        text = source.read_text()
        imports = re.findall(r"(?m)^\s*(?:public\s+)?import\s+([\w.']+)\s*$", text)
        local_imports = {name for name in imports if name in graph}
        require(local_imports == set(graph[module]), "source/import graph disagreement: " + module)
        require(not any(name.startswith(("FM06.", "W09")) for name in imports),
                "FM06/W09 dependency in upstream source: " + module)
        base = analytic / "build/lib" / module_path
        require(base.with_suffix(".olean").is_file(), "missing upstream object: " + module)
        for suffix in sorted(COMPANION_SUFFIXES):
            original = Path(str(base) + suffix)
            if not original.is_file():
                continue
            relative = original.relative_to(analytic / "build/lib")
            target = destination / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(original, target)
            files[str(relative)] = {"sha256": sha(target), "bytes": target.stat().st_size}
    require(not (destination / "FM06").exists()
            and not any(destination.glob("W09*")), "archived FM06/W09 must stay off the search path")
    return {"modules": sorted(selected), "files": files,
            "excluded": ["archived FM06 objects", "archived W09 objects", "conductor/audit module"]}


def restore(args):
    pin = read_json(args.pin)
    validate_pin(pin)
    args.accepted.mkdir(parents=True, exist_ok=True)
    archive = args.archive or args.accepted / "analytic.zip"
    if args.archive is None:
        download(pin, archive)
    analytic = args.accepted / "analytic"
    member_count = unpack(archive, analytic, pin)
    verdict = validate_verdict(analytic / "verdict.json", ANALYTIC_ROOTS)
    require(verdict["mode"] == "lls-and-conductor", "six-root analytic acceptance required")
    summary = read_json(analytic / "build/summary.json")
    require(summary["root"] == "W09AnalyticAudit" and not summary["failed"]
            and not summary["pending"] and len(summary["accepted"]) == 149,
            "complete accepted analytic build")
    for filename, expected in SOURCE_HASHES.items():
        require(sha(analytic / filename) == sha(analytic / "sources" / filename) == expected,
                "frozen bridge source " + filename)
    for filename in SHARED:
        expected = OBJECTS[filename]
        require(sha(analytic / "build/lib" / filename) == expected,
                "analytic/shared W09 object " + filename)
        for base in (args.accepted / "tail", args.accepted / "full100"):
            if (base / filename).is_file():
                require(sha(base / filename) == expected, "finite/tail shared W09 object " + filename)
    require((analytic / "lake-manifest.json").read_bytes()
            == (args.accepted / "tail/lake-manifest.json").read_bytes(), "analytic/tail lake manifest")
    require((analytic / "lean-version.log").read_bytes()
            == (args.accepted / "tail/lean-version.log").read_bytes(), "analytic/tail compiler")
    isolation = isolate(analytic, args.accepted / "analytic-upstream")
    receipt = {"status": "PASS", "pin": pin, "manifest_members": member_count,
               "accepted_roots": verdict["roots"], "frozen_bridge_sources": SOURCE_HASHES,
               "shared_objects": {name: OBJECTS[name] for name in SHARED},
               "isolation": isolation,
               "scope": "Accepted analytic archive recovered. Only 140 upstream modules exposed; the two W09 LLS adapters must be freshly compiled and audited."}
    (args.accepted / "analytic-recovery.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({"status": "PASS", "manifest_members": member_count,
                      "isolated_upstream_modules": len(isolation["modules"]), "shared_W09_objects": len(SHARED)}))


def foundation(args):
    analytic = args.accepted / "analytic"
    comparisons = {}
    for module in ("PrimeOrder", "InverseObstruction"):
        relative = Path("FM06") / module
        fresh_source = args.project / relative.with_suffix(".lean")
        old_source = analytic / "sources" / relative.with_suffix(".lean")
        require(sha(fresh_source) == sha(old_source), "fresh pinned foundation source " + module)
        fresh_object = args.project / ".lake/build/lib/lean" / relative.with_suffix(".olean")
        old_object = analytic / "build/lib" / relative.with_suffix(".olean")
        comparisons[str(relative)] = {"source_sha256": sha(fresh_source),
                                      "fresh_olean_sha256": sha(fresh_object),
                                      "archived_olean_sha256": sha(old_object),
                                      "objects_equal": sha(fresh_object) == sha(old_object)}
    require((args.project / "lake-manifest.json").read_bytes()
            == (analytic / "lake-manifest.json").read_bytes(), "fresh foundation manifest")
    receipt = {"status": "PASS", "comparisons": comparisons,
               "scope": "Fresh foundation sources match exact analytic sources. Archived FM06 objects are excluded; fresh bridge compilation supplies the compatibility gate even if compiled object bytes differ."}
    (args.accepted / "foundation-comparison.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt, indent=2))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    restore_parser = sub.add_parser("restore")
    restore_parser.add_argument("--pin", type=Path, required=True)
    restore_parser.add_argument("--accepted", type=Path, required=True)
    restore_parser.add_argument("--archive", type=Path)
    restore_parser.set_defaults(action=restore)
    foundation_parser = sub.add_parser("foundation")
    foundation_parser.add_argument("--accepted", type=Path, required=True)
    foundation_parser.add_argument("--project", type=Path, required=True)
    foundation_parser.set_defaults(action=foundation)
    args = parser.parse_args()
    args.action(args)


if __name__ == "__main__":
    main()
