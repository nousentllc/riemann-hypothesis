#!/usr/bin/env python3
"""Recover the exact accepted packed finite imports and check shared modules."""
import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import zipfile

REPO = "nousentllc/riemann-hypothesis"
RUN = 48490324438
JOB = 148959352878
HEAD = "d503cd7a67e66461236a8df0a7873b376ef6b1e4"
ARTIFACT = 16376155932
SIZE = 116841781
DIGEST = "928798cec4587f9f35d3206cce4d6f1e6d7e28d3083ae889b1708172faf4c343"
BRANCH = "experiments/fm06-w07-formal-closure"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(value, message):
    if not value:
        raise ValueError(message)


def sha(path):
    with path.open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def api(path):
    return json.loads(subprocess.check_output(["gh", "api", f"repos/{REPO}/{path}"]))


def download(destination):
    require(os.environ["GITHUB_REPOSITORY"] == REPO, "repository")
    run = api(f"actions/runs/{RUN}/attempts/1")
    require(run["id"] == RUN and run["run_attempt"] == 1 and run["head_sha"] == HEAD
            and run["head_branch"] == BRANCH and run["status"] == "completed"
            and run["conclusion"] == "success" and run["event"] == "push"
            and run["path"] == ".github/workflows/fm06-w14g3-packed-integration.yml"
            and run["head_repository"]["full_name"] == REPO, "source run")
    jobs = api(f"actions/runs/{RUN}/attempts/1/jobs?per_page=100")
    require(jobs["total_count"] == 1 and len(jobs["jobs"]) == 1, "source jobs")
    job = jobs["jobs"][0]
    require(job["id"] == JOB and job["name"] == "assemble" and job["status"] == "completed"
            and job["conclusion"] == "success" and job["run_attempt"] == 1, "accepted job")
    a = api(f"actions/artifacts/{ARTIFACT}")
    require(a["id"] == ARTIFACT and a["name"] == f"fm06-w14g3-packed-{RUN}-1"
            and a["size_in_bytes"] == SIZE and a["digest"] == "sha256:" + DIGEST
            and a["workflow_run"]["id"] == RUN and a["workflow_run"]["head_sha"] == HEAD
            and not a["expired"], "source artifact")
    headers = f"Authorization: Bearer {os.environ['GH_TOKEN']}\nAccept: application/vnd.github+json\n"
    subprocess.run(["curl", "--retry", "3", "--fail", "--silent", "--show-error", "--location",
                    "--header", "@-", "--output", str(destination),
                    f"https://api.github.com/repos/{REPO}/actions/artifacts/{ARTIFACT}/zip"],
                   input=headers.encode(), check=True)
    return {"run": run, "job": job, "artifact": a}


def extract_verified(archive, out):
    require(archive.stat().st_size == SIZE and sha(archive) == DIGEST, "archive identity")
    require(not out.exists(), "destination must be new")
    out.mkdir(parents=True)
    with zipfile.ZipFile(archive) as z:
        names = z.namelist()
        require(len(names) == len(set(names)), "duplicate archive member")
        for item in z.infolist():
            path = PurePosixPath(item.filename)
            require(not path.is_absolute() and ".." not in path.parts
                    and "\\" not in item.filename and not stat.S_ISLNK(item.external_attr >> 16),
                    "unsafe archive member")
        require(z.testzip() is None, "archive CRC")
        manifest = {}
        for line in z.read("SHA256SUMS").decode().splitlines():
            match = re.fullmatch(r"([0-9a-f]{64})  \./(.+)", line)
            require(match is not None and match[2] not in manifest, "manifest syntax")
            manifest[match[2]] = match[1]
        files = {item.filename for item in z.infolist() if not item.is_dir()}
        require(set(manifest) == {name for name in files if PurePosixPath(name).name != "SHA256SUMS"},
                "manifest completeness")
        for name, digest in manifest.items():
            with z.open(name) as source:
                require(hashlib.file_digest(source, "sha256").hexdigest() == digest,
                        f"member digest {name}")
        z.extractall(out)
    verdict = json.loads((out / "integration-verdict.json").read_text())
    expected = {"FM06.FiniteSharp.OddPremise", "FM06.FiniteSharp.finiteSharpFromOdd",
                "FM06.FinalBandIntegration.finalBandFromOdd"}
    expected.update(f"FM06.SmallBandIntegration.band{i}" for i in range(1, 8))
    require(verdict["status"] == "PASS" and set(verdict["roots"]) == expected
            and all(set(v) <= ALLOWED for v in verdict["roots"].values()), "finite verdict")
    require((out / "imports/integration-verdict.json").read_bytes()
            == (out / "integration-verdict.json").read_bytes(), "import verdict")
    return manifest


def compare_shared(out, manifest, common, production):
    checks = []
    if common is not None:
        for candidate in sorted(common.glob("*.lean")):
            prior = out / candidate.name
            if prior.is_file():
                require(sha(candidate) == manifest[candidate.name], f"shared source {candidate.name}")
                checks.append({"path": str(candidate), "kind": "source", "sha256": sha(candidate)})
    for imported in sorted((out / "imports").glob("*.olean")):
        for directory in (common, production):
            if directory is None:
                continue
            prior = directory / imported.name
            if prior.is_file():
                require(sha(prior) == manifest["imports/" + imported.name],
                        f"shared compiled module {imported.name}")
                checks.append({"path": str(prior), "kind": "olean", "sha256": sha(prior)})
    return checks


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("out", type=Path)
    parser.add_argument("--archive", type=Path)
    parser.add_argument("--common", type=Path)
    parser.add_argument("--production-imports", type=Path)
    args = parser.parse_args()
    archive = args.archive or args.out.with_suffix(".zip")
    metadata = None if args.archive else download(archive)
    manifest = extract_verified(archive, args.out)
    comparisons = compare_shared(args.out, manifest, args.common, args.production_imports)
    imports = {p.name: sha(p) for p in sorted((args.out / "imports").glob("*.olean"))}
    require({"FiniteSharpFromOdd.olean", "SmallBands.olean", "FinalBandFromOdd.olean",
             "W09Elementary.olean", "QuadAll.olean", "FastArithmetic.olean"} <= set(imports),
            "required imports")
    receipt = {"status": "PASS", "run": RUN, "job": JOB, "attempt": 1, "head": HEAD,
               "artifact": ARTIFACT, "sha256": DIGEST, "bytes": SIZE,
               "manifest_members": len(manifest), "imports": imports,
               "shared_comparisons": comparisons,
               "metadata_checked": metadata is not None,
               "scope": "Exact accepted G3 imports recovered. New theorem acceptance requires compilation."}
    (args.out / "g3-recovery-receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    if metadata:
        (args.out / "g3-source-metadata.json").write_text(json.dumps(metadata, indent=2) + "\n")
    print(json.dumps({k: v for k, v in receipt.items() if k not in ("imports", "shared_comparisons")}))


if __name__ == "__main__":
    main()
