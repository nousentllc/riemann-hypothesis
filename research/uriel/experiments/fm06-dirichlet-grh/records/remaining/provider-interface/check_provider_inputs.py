"""Compare exact Git inputs to the public provider cache and hash-check two wrapper imports."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import re
import subprocess

REVISION = "507a75d91d131d627b380df4e32f6e9fb21dd067"
BASE = "https://rh-cache.taucetiproject.org"
REPO = "leanprover-community/riemann-hypothesis"
IMPORTS = ("Main", "Development.AbelianVarietyTheory.Proofs.HomogeneousIdeals.DedekindZetaEqSumRealEisenstein")


def sha(data):
    return hashlib.sha256(data).hexdigest()


def compare(repo, scratch, offline):
    scratch.mkdir(parents=True, exist_ok=True)
    def git(*args):
        return subprocess.check_output(["git", "-C", repo, *args])
    def pinned(path):
        local = scratch / path
        data = local.read_bytes() if local.is_file() else git("show", REVISION + ":" + path)
        oid = git("rev-parse", REVISION + ":" + path).decode().strip()
        assert hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest() == oid
        return data
    def fetch(key, name, limit):
        destination = scratch / name
        if not offline:
            subprocess.run(["curl", "--fail", "--silent", "--show-error", "--location",
                            "--max-filesize", str(limit), "--max-time", "90",
                            "--output", destination, BASE + "/" + key], check=True)
        assert 0 < destination.stat().st_size <= limit
        return destination.read_bytes()
    ident = dict(source_tree=git("rev-parse", REVISION + ":src").decode().strip(), build_roots={},
                 lakefile_sha256=sha(pinned("lakefile.toml")), manifest_sha256=sha(pinned("lake-manifest.json")),
                 toolchain=pinned("lean-toolchain").decode().strip())
    descriptor = json.loads(pinned("scripts/cache-baselines.json"))["toolchains"][ident["toolchain"]]
    assert ident["manifest_sha256"] == descriptor["dependency_manifest_sha256"]
    fp = sha(json.dumps(ident, sort_keys=True, separators=(",", ":")).encode())
    pointer = "ci/inputs/" + fp + ".json"
    response = fetch(pointer, "ci-input-response.json", 2**21)
    index = json.loads(response)
    baseline = descriptor["baseline"]
    for record in (index, index["receipt"]):
        assert all(record[k] == v for k, v in ident.items()) and record["build_exit_code"] == 0
        assert record["input_fingerprint"] == fp and record["candidate_head"] == baseline["revision"]
    assert index["repository"] == REPO and index["receipt"]["toolchain_commit"] == descriptor["commit"]
    assert git("rev-parse", baseline["revision"] + ":src").decode().strip() == ident["source_tree"]
    map_hash, manifest_hash = baseline["map_sha256"], baseline["manifest_sha256"]
    assert index["map_sha256"] == map_hash and index["module_manifest_sha256"] == manifest_hash
    assert index["map_key"] == "ci/maps/" + map_hash + ".jsonl"
    assert index["module_manifest_key"] == "ci/module-manifests/" + manifest_hash + ".jsonl.gz"
    lake_map = fetch(index["map_key"], "ci-map.jsonl", 2**26)
    compressed = fetch(index["module_manifest_key"], "ci-modules.jsonl.gz", 2**26)
    assert sha(lake_map) == map_hash and sha(compressed) == manifest_hash
    assert len(compressed) == index["module_manifest_bytes"]
    version, *entries = map(json.loads, lake_map.splitlines())
    assert version == "2026-03-17"
    artifacts = dict(entries)
    assert len(entries) == len(artifacts)
    header, *rows = map(json.loads, gzip.decompress(compressed).splitlines())
    assert all(header[k] == v for k, v in ident.items()) and header["input_fingerprint"] == fp
    assert header["map_sha256"] == map_hash and len(rows) == header["modules"] == len(artifacts)
    names = {row[0] for row in rows}
    indexed = {key: archive for _, key, archive, _ in rows}
    assert len(names) == len(rows) and indexed == artifacts
    assert all(re.fullmatch(r"[0-9a-f]{16}\.ltar", a) and re.fullmatch(r"[0-9a-f]{64}", s)
               for _, _, a, s in rows)
    paths = git("ls-tree", "-rz", "--name-only", REVISION, "src").decode().split("\0")
    sources = {s[4:-5].replace("/", ".") for s in paths if s.endswith(".lean")}
    assert sources - names == {"Challenge"} and not names - sources
    roots = {}
    for module, _, archive, checksum in rows:
        if module in IMPORTS:
            url_key = "artifacts/" + REPO + "/" + archive[:-5] + ".art"
            blob = fetch(url_key, archive, 2**24)
            assert sha(blob) == checksum
            roots[module] = dict(bytes=len(blob), sha256=checksum, url=BASE + "/" + url_key)
    assert set(roots) == set(IMPORTS)
    return dict(provider_revision=REVISION, cache_revision=baseline["revision"], identity=ident,
                input_fingerprint=fp, ci_index_url=BASE + "/" + pointer, index_sha256=sha(response),
                cache_toolchain_commit=descriptor["commit"], manifest_sha256=manifest_hash,
                manifest_bytes=len(compressed), map_sha256=map_hash, map_bytes=len(lake_map),
                git_lean_sources=len(sources), matched_cache_modules=len(rows), unlisted_sources=["Challenge"],
                default_build_targets=index["receipt"]["default_targets"], wrapper_import_archives=roots,
                scope="Cache metadata and two archive payloads. No provider proof was replayed by this inventory.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--provider-repo", type=Path, required=True)
    parser.add_argument("--scratch", type=Path, required=True)
    parser.add_argument("--offline", action="store_true", help="use the downloaded files in scratch")
    args = parser.parse_args()
    print(json.dumps(compare(args.provider_repo, args.scratch, args.offline), indent=2))
