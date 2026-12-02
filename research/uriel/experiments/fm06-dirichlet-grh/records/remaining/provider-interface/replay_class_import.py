"""Build the exact six-module provider import used by the original LLS class-number bridge."""
import argparse
from hashlib import sha1, sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile

from check_provider_inputs import IMPORTS, REVISION

ROOT = IMPORTS[1]
THEOREMS = ["GlobalTheory.LFunction_one_and_mean_log_eta", "GlobalTheory.exists_isIdealClassPoint"]


def replay(args):
    records, lls, build, bins = (p.resolve() for p in (args.records, args.lls, args.build, args.bin))
    sys.path[:0] = [str(records / "remaining"), str(records / "chunk0")]
    from replay_remaining import STANDARD, digest, read, timed, write
    from audit_stream import inspect
    graph = dict(map(json.loads, args.headers.open()))
    chosen, pending = set(), [ROOT]
    while pending:
        n = pending.pop()
        if n not in chosen:
            chosen.add(n)
            pending.extend(d for d in graph[n] if d in graph)
    old = read(Path(__file__).with_name("provider-import-closure.json"))
    info = old["roots"][ROOT]
    assert len(chosen) == info["modules"] == 6
    assert sha256("".join(n + "\n" for n in sorted(chosen)).encode()).hexdigest() == info["module_list_sha256"]
    paths = {"src/" + n.replace(".", "/") + ".lean" for n in chosen}
    paths.update(["lakefile.toml","lake-manifest.json","lean-toolchain"])
    build.mkdir(parents=True, exist_ok=True)
    evidence = build / "receipts"
    evidence.mkdir(exist_ok=True)
    source_hashes = {}
    project = "riemann-hypothesis-" + REVISION + "/"
    with tarfile.open(args.archive, mode="r|gz") as tar:
        for entry in tar:
            if not entry.name.startswith(project):
                continue
            path = entry.name[len(project):]
            if path not in paths:
                continue
            assert entry.isreg() and path not in source_hashes
            data = tar.extractfile(entry).read()
            oid = subprocess.check_output(["git","-C",args.provider_repo,"rev-parse",REVISION + ":" + path], text=True).strip()
            assert sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest() == oid
            source_hashes[path] = sha256(data).hexdigest()
            target = build / path
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)
    assert source_hashes.keys() == paths
    assert sum((build / p).stat().st_size for p in paths if p.startswith("src/")) == info["source_bytes"]
    package_pins = {p["name"]: p["rev"] for p in read(build / "lake-manifest.json")["packages"]}
    installed = {p["name"]: p["rev"] for p in read(lls / "lake-manifest.json")["packages"]}
    assert all(installed[n] == v for n, v in package_pins.items())
    packages = build / ".lake/packages"
    packages.mkdir(parents=True, exist_ok=True)
    for name in package_pins:
        actual = (lls / ".lake/packages" / name).resolve(strict=True)
        link = packages / name
        if not link.exists():
            link.symlink_to(actual, target_is_directory=True)
        assert link.resolve(strict=True) == actual
    pins = read(records / "remaining/frontier/input-pins.json")["binaries"]
    assert all(digest(bins / name) == value for name, value in pins.items())
    base = dict(os.environ, PATH=str(bins) + os.pathsep + os.environ["PATH"], LEAN_NUM_THREADS="1")
    def run(label, tool, *cmd, env=base, export=None):
        return timed(evidence, build, env, bins, label, tool, *cmd, export=export)
    write(evidence / "inputs.json", dict(sources=source_hashes, dependencies=package_pins, provider=REVISION,
          tools=dict(**pins, lake=digest(bins / "lake"))))
    run("build", "lake", "build", "+" + ROOT + ":olean")
    paths = subprocess.check_output([bins/"lake","env","printenv","LEAN_PATH"], cwd=build, env=base, text=True)
    env = dict(base, LEAN_PATH=os.pathsep.join(str((build/p).resolve()) for p in paths.strip().split(os.pathsep)))
    (build / "ClassImportReadback.lean").write_text("import " + ROOT + "\n" +
          "".join(f"#check {name}\n#print axioms {name}\n" for name in THEOREMS))
    run("types", "lean", "ClassImportReadback.lean", env=env)
    readback = (evidence / "types.log").read_text()
    reported = {name: {axiom.strip() for axiom in values.split(",")} for name, values in
                re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]+)\]", readback)}
    assert set(reported) == set(THEOREMS) and all(a == STANDARD for a in reported.values())
    stream = build / "class-import.ndjson"
    exp = run("export", "leanexport", ROOT, "--", *THEOREMS, env=env, export=stream)
    audit = inspect(stream, exp, STANDARD)
    write(evidence / "stream-audit.json", audit)
    lean = run("leanchecker", "leanchecker", "--from-export", stream.name, env=env)
    ron = run("conron", "con-ron", "--verified", "--jobs=2", stream.name, env=env)
    assert "kernel accepts" in (evidence / "leanchecker.log").read_text()
    m = re.search(r"^con-ron: accepted (\d+) declarations \(--verified\)$",
                  (evidence / "conron.log").read_text(), re.M)
    assert m
    write(evidence/"result.json", dict(**audit, lean=lean["wall_seconds"], conron=ron["wall_seconds"],
          declarations=int(m[1]), built_modules=len(chosen), provider=REVISION))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for key in ("records","lls","build","bin","headers","archive","provider-repo"):
        p.add_argument("--" + key, type=Path, required=True)
    replay(p.parse_args())
