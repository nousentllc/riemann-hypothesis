"""Reconstruct the exact Thm11 source cone and apply accepted Lean4.35 edits.

This script does not establish any theorem. All output sources are compiled
by the separate pinned Lean build. Only the14 applicable historical hunks
are used;41 upstream modules still require first-time4.35 compilation.
"""
import argparse
import hashlib
import io
import json
import re
import shutil
import subprocess
import tarfile
import urllib.request
from pathlib import Path

ARCHIVES = {
    "senamakel/lls-grh": ("649ccd812871bba1c41e7a9783ac267d4bdce574", 275425, "1ac6632ee3a5d7ad44144540af7f2ab940c47c2e0a034064ad1fa1bcd21feaf2"),
    "senamakel/erdos-985": ("9538edb73dc72c8fdc04b4e0df076c8930ee2fba", 321693, "54fffc7734677bc857bc3fcdff4221409cc1fc3bc90e6f1f3df476bf6a47b33f"),
    "senamakel/conjectures-lean": ("129ad575cc65def1860a32a691e106dfe1601bd7", 19684, "29b5d42447b134f812da6983e3db6f4b0e41de8cd018bff29c977bb6ce2961db"),
    "senamakel/robin-rh": ("dfa8d63d0b935d1d17e8960c2291ba562bf60905", 44969, "eabc12a1868dceae60186b143a646bc68a1120d6359d38d211be27da40efa644"),
}
LOCAL_MODULES = (
    "W09Elementary", "W09CoefficientLower", "W09GlobalEnvelope",
    "W09ConductorSaving", "W09LLSStatementAdapter", "W09LLSFromGRH",
    "W09AnalyticAudit",
)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def require(value, message):
    if not value:
        raise ValueError(message)

def read_tar_member(data, path):
    with tarfile.open(fileobj=io.BytesIO(data), mode="r:gz") as tf:
        names = [m for m in tf.getmembers() if m.isfile() and m.name.endswith("/" + path)]
        require(len(names) == 1, "ambiguous archive member: " + path)
        return tf.extractfile(names[0]).read()

def reconstruct(study, w04_lean, destination, output, source_snapshot=None):
    study, w04_lean, destination, output = map(Path, (study, w04_lean, destination, output))
    for item in json.loads((study / "INPUTS.json").read_text())["files"]:
        data = (study / item["path"]).read_bytes()
        require(len(data) == item["bytes"] and sha(data) == item["sha256"],
                "committed study input mismatch: " + item["path"])
    require(not destination.exists(), "destination must be fresh")
    destination.mkdir(parents=True)
    output.mkdir(parents=True, exist_ok=True)
    source_map = json.loads((study / "source-map.json").read_text())["modules"]
    require(len(source_map) == 139, "wrong upstream source count")
    prior = json.loads((study / "compat/PRIOR-COMPATIBILITY.json").read_text())
    matched = []
    archive_bytes = {}
    archive_records = []
    if source_snapshot is None:
        for repo, (ref, size, digest) in ARCHIVES.items():
            url = "https://codeload.github.com/" + repo + "/tar.gz/" + ref
            with urllib.request.urlopen(url, timeout=60) as response:
                data = response.read()
            require(len(data) == size and sha(data) == digest, "archive identity mismatch: " + repo)
            archive_bytes[repo] = data
            archive_records.append({"repository": repo, "ref": ref, "bytes": size, "sha256": digest})
    for item in source_map:
        repo, ref = item["repository"], item["ref"]
        require(repo in ARCHIVES and ref == ARCHIVES[repo][0], "unapproved source pin")
        data = ((Path(source_snapshot) / item["path"]).read_bytes() if source_snapshot
                else read_tar_member(archive_bytes[repo], item["path"]))
        require(sha(data) == item["sha256"], "upstream source SHA mismatch: " + item["module"])
        blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        require(blob == item["git_blob_sha1"], "upstream Git blob mismatch: " + item["module"])
        target = destination / item["path"]
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
        if item["module"] in prior["prior_source_matches"]:
            require(sha(data) == prior["prior_source_matches"][item["module"]], "historical source mismatch")
            matched.append(item["module"])
    require(len(matched) == 98, "wrong historical overlap count")

    original_patch = (study / "compat/native-435-compat.patch").read_bytes()
    sections = re.split(r"(?=^--- a/)", original_patch.decode(), flags=re.M)
    selected, paths, omitted = [], [], []
    for section in sections:
        if not section.strip():
            continue
        match = re.match(r"--- a/([^\n]+)\n\+\+\+ b/([^\n]+)\n", section)
        require(match and match[1] == match[2], "malformed historical patch header")
        relative = match[1]
        require(not Path(relative).is_absolute() and ".." not in Path(relative).parts, "unsafe patch path")
        if (destination / relative).is_file():
            selected.append(section)
            paths.append(relative)
        else:
            omitted.append(relative)
    require(len(paths) == 14 and omitted == ["OrderWitness.lean"], "historical patch selection mismatch")
    selected_patch = "".join(selected).encode()
    (output / "selected-compat.patch").write_bytes(selected_patch)
    result = subprocess.run(["patch", "--batch", "--forward", "--fuzz=0", "-p1", "-d", str(destination)],
                            input=selected_patch, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (output / "compat-patch.log").write_bytes(result.stdout)
    require(result.returncode == 0, "historical patch did not apply exactly")
    expected = json.loads((study / "compat/native-435-patch-output.json").read_text())
    patched = {}
    for path in paths:
        digest = sha((destination / path).read_bytes())
        require(digest == expected[path], "historical patched output mismatch: " + path)
        patched[path] = digest
    shim = (study / "compat/NonvanishingCompat.lean").read_bytes()
    require(sha(shim) == expected["NonvanishingCompat.lean"], "compatibility shim mismatch")
    (destination / "NonvanishingCompat.lean").write_bytes(shim)

    (destination / "FM06").mkdir()
    for name in ("PrimeOrder", "InverseObstruction"):
        shutil.copyfile(w04_lean / "FM06" / (name + ".lean"), destination / "FM06" / (name + ".lean"))
    for name in LOCAL_MODULES:
        shutil.copyfile(study / (name + ".lean"), destination / (name + ".lean"))

    graph = {}
    for path in destination.rglob("*.lean"):
        module = ".".join(path.relative_to(destination).with_suffix("").parts)
        imported = re.findall(r"^(?:public |private |meta )?import ([A-Za-z0-9_.]+)\s*$", path.read_text(), re.M)
        graph[module] = imported
    unresolved = sorted({m for imports in graph.values() for m in imports
                         if m not in graph and not m.startswith(("Mathlib", "Lean", "Batteries", "Aesop", "Qq"))})
    require(not unresolved, "unresolved project imports: " + repr(unresolved))
    inventory = [{"path": p.relative_to(destination).as_posix(), "bytes": p.stat().st_size,
                  "sha256": sha(p.read_bytes())} for p in sorted(destination.rglob("*.lean"))]
    (output / "prepared-source-inventory.json").write_text(json.dumps(inventory, indent=2) + "\n")
    record = {
        "status": "SOURCE-PREPARED-NOT-COMPILED",
        "upstream_modules": 139,
        "historical_overlap": len(matched),
        "new_upstream_modules_requiring_435_build": 41,
        "historical_patch_sha256": sha(original_patch),
        "selected_patch_sha256": sha(selected_patch),
        "historical_patch_outputs_verified": patched,
        "compatibility_shim_sha256": sha(shim),
        "source_recovery_run": prior["source_recovery_run"],
        "archives": archive_records,
        "local_snapshot_mode": source_snapshot is not None,
        "local_module_count": len(graph),
        "root": "W09AnalyticAudit",
        "grh_provider_imported": False,
    }
    (output / "preparation.json").write_text(json.dumps(record, indent=2) + "\n")
    print(json.dumps(record, indent=2))

if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("study", type=Path)
    p.add_argument("w04_lean", type=Path)
    p.add_argument("destination", type=Path)
    p.add_argument("output", type=Path)
    p.add_argument("--source-snapshot", type=Path)
    args = p.parse_args()
    reconstruct(args.study, args.w04_lean, args.destination, args.output, args.source_snapshot)
