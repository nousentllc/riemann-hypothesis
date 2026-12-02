"""Replay the original classNumberFormula declaration in isolation from the GRH declarations."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

from replay_class_import import ROOT, THEOREMS


def replay(args):
    lls, bins, build = (p.resolve() for p in (args.lls, args.bin, args.build))
    records = args.records.resolve()
    sys.path[:0] = [str(records / "remaining"), str(records / "chunk0")]
    from replay_remaining import STANDARD, digest, read, timed, write
    from audit_stream import inspect
    evidence = build / "receipts"
    evidence.mkdir(parents=True, exist_ok=True)
    source = lls / "Unconditional/LLSUnconditional.lean"
    assert digest(source) == "d0455ece9203cc5f868669a53d47302a2b2dbb8f376758f36ce3473f17920693"
    assert digest(lls / "LLS/Statement2.lean") == "2c5e1a83e04cf179c2653d5ca5d0cd115ee13fc5c418d6d3ebacd97eede10ba0"
    full = source.read_bytes()
    left = full.index(b"theorem classNumberFormula :")
    right = full.index(b"\ntheorem classNumberUpperBoundOddWith_unconditional", left)
    block = full[left:right]
    assert block.count(b"\ntheorem ") == 0 and full.count(block) == 1
    module = "ExactClassBridge"
    generated = ("import " + ROOT + "\nimport LLS.Statement2\n\n").encode() + block
    generated += b"\n#check classNumberFormula\n#print axioms classNumberFormula\n"
    (build / (module + ".lean")).write_bytes(generated)
    pinned = read(records / "remaining/frontier/input-pins.json")["binaries"]
    assert all(digest(bins / n) == h for n, h in pinned.items())
    c_lib = args.class_build.resolve() / ".lake/build/lib/lean"
    assert (c_lib / Path(*ROOT.split("."))).with_suffix(".olean").is_file()
    env = dict(os.environ, PATH=str(bins) + os.pathsep + os.environ["PATH"], LEAN_NUM_THREADS="1")
    paths = subprocess.check_output([bins/"lake","env","printenv","LEAN_PATH"], cwd=lls, env=env, text=True)
    env["LEAN_PATH"] = os.pathsep.join(map(str, [build, c_lib, *[(lls / p).resolve() for p in paths.strip().split(os.pathsep)]]))
    def run(label, tool, *cmd, export=None):
        return timed(evidence, build, env, bins, label, tool, *cmd, export=export)
    (build/"LLS").mkdir(exist_ok=True)
    shutil.copyfile(lls/"LLS/Statement2.lean", build/"LLS/Statement2.lean")
    run("statement", "lean", "-DautoImplicit=false", "-Dpp.unicode.fun=true",
        "-o", "LLS/Statement2.olean", "LLS/Statement2.lean")
    run("bridge", "lean", "-o", module+".olean", module+".lean")
    log = (evidence / "bridge.log").read_text()
    assert "classNumberFormula : LLS.ClassNumberFormula" in log
    found = re.search(r"'classNumberFormula' depends on axioms:\s*\[([^\]]+)\]",log)
    assert found and {a.strip() for a in found[1].split(",")} == STANDARD
    stream = build / "class-bridge.ndjson"
    export = run("export", "leanexport", module, "--", "classNumberFormula", export=stream)
    audit = inspect(stream, dict(export, command=[*export["command"],*THEOREMS]), STANDARD)
    write(evidence/"stream-audit.json", audit)
    lc = run("leanchecker", "leanchecker", "--from-export", stream.name)
    cr = run("conron", "con-ron", "--verified", "--jobs=2", stream.name)
    assert "kernel accepts" in (evidence / "leanchecker.log").read_text()
    match = re.search(r"^con-ron: accepted (\d+) declarations \(--verified\)$",
                      (evidence / "conron.log").read_text(), re.M)
    assert match
    write(evidence/"result.json", dict(**audit, lean=lc["wall_seconds"], conron=cr["wall_seconds"],
          declarations=int(match[1]), original_file_sha256=digest(source), byte_offsets=[left,right],
          original_declaration_sha256=hashlib.sha256(block).hexdigest(), generated_module_sha256=hashlib.sha256(generated).hexdigest()))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for key in ("records","lls","bin","build","class-build"):
        p.add_argument("--"+key, type=Path, required=True)
    replay(p.parse_args())
