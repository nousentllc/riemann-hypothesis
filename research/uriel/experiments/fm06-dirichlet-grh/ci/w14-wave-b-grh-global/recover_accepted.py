#!/usr/bin/env python3
"""Restore pinned full100/tail bytes and compare the exact shared environment."""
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

REPO = "nousentllc/riemann-hypothesis"
FULL_SHA = "4f41f9d9f578a0ac9b637038d94e5e6365d89c13bad27ae3a06c0893cb7bf9ad"
FULL_SIZE = 744955
TAIL = dict(run=48526813646, artifact=16397505967, size=3407047,
            sha256="af564ae72fc883f49b3e7198c19a81069a30198d19c22e12af66e703954f70e7",
            head="ad7e7a980071f8b43977684e4ad2278b9a289cbf")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
OBJECTS = {
    "OddScaleAll10M.olean": "07242365fcb2a083d43cd19633608806a775604ee332ce9fe105a3b2e4a894f0",
    "W09CoefficientLower.olean": "6c93c0d91c87cc9ddf73969e46a77f8b921e010df937011fbb43602c31841a1e",
    "W09GlobalEnvelope.olean": "9a23500e297ce26e5c440a2e83a3dcf2b3cc7eb34ce5275de15c9f1dffb2e466",
    "W14WaveBAdapter.olean": "6b1537e91ffa6eb567700dfb77c2f5f5e1b7f1b8118c5acc99665b3d8a845f7f",
    "W14WaveBFinite.olean": "0fe57ca22b168415929ae145ee313c899860a7dde034686dc0b26a391d8933f7",
    "W09Elementary.olean": "aa5157e97aac6ce7ab72092e6ac430edb6ca55e2473da4b0b657e4016a6c51e6",
    "W09UniformTail.olean": "f49c6f1d14c361581a3f451983da64078da4341370eec09dd67d84831165c758",
    "W09TailAdapter.olean": "f7ffd00e2365be4a6f0c76271923fed1253ae488321408f48408dd1da2b21fed",
    "W09SharpAssembly.olean": "cbccb6c85f6447c9a6eb76f559d9577aeb215d110403dd103f1006f334bf703a",
}
FINITE_ROOTS = {
    "FM06.WaveB.finitePremiseFromOdd", "FM06.WaveB.globalSharpFromOdd",
    "FM06.WaveB.oddPremise", "FM06.WaveB.finitePremise", "FM06.WaveB.globalSharpFromFinite",
}
TAIL_ROOTS = {
    "FM06.W09.TailAdapter.tailArithmetic", "FM06.W09.TailAdapter.tailSharp",
    "FM06.W09.TailAdapter.globalSharp", "FM06.W09.SharpAssembly.sharpWitnessEquality",
    "FM06.W09.SharpAssembly.globalSharpEquality", "FM06.W09.SharpAssembly.globalStrict",
    "FM06.W09.SharpAssembly.weakUniversalIffCoefficient", "FM06.W09.SharpAssembly.noStrictAtThree",
}
COMMON = (
    "OddScaleCommon", "OddExecution", "OddBudget", "FastRouting", "FastArithmetic",
    "ScalableArithmetic", "RawBridge", "RawArithmetic", "Interpretation",
    "CoordinateRank", "CertificateBridge", "ConductorReduction",
)


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def sha(path):
    with Path(path).open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def read_json(path):
    return json.loads(Path(path).read_text())


def extract(archive, destination, expected_sha, expected_size, allowed_extras=frozenset()):
    require(archive.stat().st_size == expected_size and sha(archive) == expected_sha,
            "pinned archive identity")
    require(not destination.exists(), "extraction destination must be new")
    with zipfile.ZipFile(archive) as bundle:
        names = bundle.namelist()
        require(len(names) == len(set(names)), "duplicate ZIP member")
        for item in bundle.infolist():
            path = PurePosixPath(item.filename)
            require(not path.is_absolute() and ".." not in path.parts
                    and "\\" not in item.filename and not stat.S_ISLNK(item.external_attr >> 16),
                    "unsafe ZIP member")
        manifest = {}
        for line in bundle.read("SHA256SUMS").decode().splitlines():
            match = re.fullmatch(r"([0-9a-f]{64})  (?:\./)?(.+)", line)
            require(match is not None and match[2] not in manifest, "manifest syntax")
            manifest[match[2]] = match[1]
        files = {item.filename for item in bundle.infolist() if not item.is_dir()}
        require(set(manifest) <= files, "manifest names absent from ZIP")
        require(files - set(manifest) == {"SHA256SUMS"} | set(allowed_extras), "manifest completeness")
        for name in files:
            with bundle.open(name) as source:
                digest = hashlib.file_digest(source, "sha256").hexdigest()
            if name in manifest:
                require(digest == manifest[name], "member checksum " + name)
        destination.mkdir(parents=True)
        bundle.extractall(destination)
    return manifest


def validate_verdict(path, roots):
    verdict = read_json(path)
    require(verdict["status"] == "PASS" and set(verdict["roots"]) == roots,
            "accepted root inventory " + str(path))
    require(all(set(value) <= ALLOWED for value in verdict["roots"].values()),
            "accepted axiom inventory")
    return verdict


def compare_production(original, current):
    for key in ("status", "run", "pin", "import_bytes", "module_count", "group_and_batch_root_count"):
        require(current[key] == original[key], "production receipt mismatch " + key)
    require(len(current["batches"]) == len(original["batches"]) == 100, "100 producer batches")
    for previous, recovered in zip(original["batches"], current["batches"]):
        for key in previous:
            if key != "origin":
                require(recovered[key] == previous[key], "changed production batch " + str(previous["batch"]) + " " + key)


def download_tail(archive):
    require(os.environ["GITHUB_REPOSITORY"] == REPO, "repository")
    def api(path):
        return json.loads(subprocess.check_output(["gh", "api", "repos/" + REPO + "/" + path]))
    run = api(f"actions/runs/{TAIL['run']}/attempts/1")
    require(run["id"] == TAIL["run"] and run["run_attempt"] == 1 and run["head_sha"] == TAIL["head"]
            and run["status"] == "completed" and run["conclusion"] == "success"
            and run["path"] == ".github/workflows/fm06-w09-tail-adapter.yml"
            and run["head_repository"]["full_name"] == REPO, "accepted tail run")
    artifact = api(f"actions/artifacts/{TAIL['artifact']}")
    require(artifact["id"] == TAIL["artifact"] and artifact["size_in_bytes"] == TAIL["size"]
            and artifact["digest"] == "sha256:" + TAIL["sha256"] and not artifact["expired"]
            and artifact["name"] == f"fm06-w09-tail-interface-{TAIL['run']}-1"
            and artifact["workflow_run"]["id"] == TAIL["run"]
            and artifact["workflow_run"]["head_sha"] == TAIL["head"], "accepted tail artifact")
    headers = f"Authorization: Bearer {os.environ['GH_TOKEN']}\nAccept: application/vnd.github+json\n"
    subprocess.run(["curl", "--retry", "3", "--fail", "--silent", "--show-error", "--location",
                    "--header", "@-", "--output", str(archive),
                    f"https://api.github.com/repos/{REPO}/actions/artifacts/{TAIL['artifact']}/zip"],
                   input=headers.encode(), check=True)
    archive.with_suffix(".metadata.json").write_text(json.dumps({"run": run, "artifact": artifact}, indent=2) + "\n")


def restore(args):
    args.out.mkdir(parents=True, exist_ok=True)
    full = args.out / "full100"
    tail = args.out / "tail"
    full_manifest = extract(args.full_archive, full, FULL_SHA, FULL_SIZE)
    archive = args.tail_archive or args.out / "tail.zip"
    if args.tail_archive is None:
        download_tail(archive)
    tail_manifest = extract(archive, tail, TAIL["sha256"], TAIL["size"],
                            {"__pycache__/audit_tail.cpython-312.pyc", "__pycache__/audit_tail.cpython-312.opt-1.pyc"})
    finite = validate_verdict(full / "finite-adapter-verdict.json", FINITE_ROOTS)
    require(finite["source_commit"] == "0fe9efe233b55ebd4b80b565fd34074abd56cda9", "finite source commit")
    aggregate = validate_verdict(full / "OddScaleAll10M-verdict.json", {"FM06.OddScale.B10000000Y167.completeOdd"})
    require(aggregate["batches"] == 100 and aggregate["B"] == 10000000 and aggregate["cutoff"] == 167, "aggregate domain")
    validate_verdict(tail / "verdict.json", TAIL_ROOTS)
    for name, expected in OBJECTS.items():
        candidates = [p / name for p in (full, tail) if (p / name).is_file()]
        require(bool(candidates) and all(sha(p) == expected for p in candidates), "accepted object " + name)
    require((full / "finite-lean-version.log").read_bytes() == (tail / "lean-version.log").read_bytes(), "full/tail compiler identity")
    receipt = {
        "status": "PASS", "full100_archive_sha256": FULL_SHA, "tail_archive_sha256": TAIL["sha256"],
        "full100_manifest_members": len(full_manifest), "tail_manifest_members": len(tail_manifest),
        "accepted_objects": OBJECTS,
        "scope": "Exact accepted proof bytes recovered; same-environment global composition remains to compile.",
    }
    (args.out / "accepted-recovery.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt, indent=2))


def environment(args):
    full, tail = args.accepted / "full100", args.accepted / "tail"
    prior_g3 = read_json(full / "g3-recovery-receipt.json")
    current_g3 = read_json(args.g3 / "g3-recovery-receipt.json")
    for key in ("status", "run", "job", "attempt", "head", "artifact", "sha256", "bytes", "imports"):
        require(current_g3[key] == prior_g3[key], "G3 identity " + key)
    require((args.project / "lake-manifest.json").read_bytes() == (args.g3 / "lake-manifest.json").read_bytes()
            == (tail / "lake-manifest.json").read_bytes(), "shared lake manifest")
    version = subprocess.check_output(["lake", "env", "lean", "--version"], cwd=args.project)
    require(version == (tail / "lean-version.log").read_bytes() == (args.g3 / "lean-version.log").read_bytes(), "live compiler identity")
    for name in ("W09Elementary.lean", "FiniteSharpFromOdd.lean"):
        require((full / "finite-sources" / name).read_bytes() == (args.g3 / name).read_bytes(), "G3 shared source " + name)
    for name, expected in current_g3["imports"].items():
        require(sha(args.g3 / "imports" / name) == expected, "G3 imported bytes " + name)
        for other in (full, tail):
            if (other / name).exists():
                require(sha(other / name) == expected, "shared object differs " + name)
    args.common.mkdir(parents=True, exist_ok=True)
    for name in COMMON:
        shutil.copyfile(args.g3 / (name + ".lean"), args.common / (name + ".lean"))
    receipt = {"status": "PASS", "common_modules_reused": list(COMMON),
               "shared_environment": "Exact G3/full100/tail common object, source, Lean version, and lake-manifest identities match."}
    (args.accepted / "environment-receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt, indent=2))


def production(args):
    original = read_json(args.accepted / "full100/recovery-receipt.json")
    current = read_json(args.receipt)
    compare_production(original, current)
    require(len(list(args.imports.glob("*.olean"))) == 2100, "producer object count")
    for batch in current["batches"]:
        require(sha(args.imports / (batch["module"] + ".olean")) == batch["olean_sha256"], "batch root object")
    output = {"status": "PASS", "batches": 100, "module_count": 2100,
              "producer_receipt_sha256": sha(args.receipt), "logical_import_bytes": current["import_bytes"],
              "scope": "Existing production recovery verified every archive manifest and extracted object; all batch identities match the accepted full100 receipt."}
    (args.accepted / "production-match.json").write_text(json.dumps(output, indent=2) + "\n")
    print(json.dumps(output, indent=2))


def main():
    parser = argparse.ArgumentParser()
    sub = parser.add_subparsers(dest="command", required=True)
    restore_parser = sub.add_parser("restore")
    restore_parser.add_argument("--full-archive", type=Path, required=True)
    restore_parser.add_argument("--tail-archive", type=Path)
    restore_parser.add_argument("--out", type=Path, required=True)
    restore_parser.set_defaults(action=restore)
    env_parser = sub.add_parser("environment")
    for option in ("accepted", "g3", "project", "common"):
        env_parser.add_argument("--" + option, type=Path, required=True)
    env_parser.set_defaults(action=environment)
    production_parser = sub.add_parser("production")
    for option in ("accepted", "receipt", "imports"):
        production_parser.add_argument("--" + option, type=Path, required=True)
    production_parser.set_defaults(action=production)
    args = parser.parse_args()
    args.action(args)


if __name__ == "__main__":
    main()
