"""Check equality of the pinned GRH premise definitions and an altered-threshold control."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys


def replay(args):
    records = args.records.resolve()
    sys.path[:0] = [str(records / "remaining"), str(records / "chunk0")]
    from replay_remaining import STANDARD, digest, read, timed, write
    from audit_stream import inspect

    src = Path(__file__).resolve().parent
    build = args.build.resolve()
    out = build / "receipts"
    out.mkdir(parents=True, exist_ok=True)
    bins, lls = args.bin.resolve(strict=True), args.lls.resolve(strict=True)
    pins = read(records / "remaining/frontier/input-pins.json")["binaries"]
    assert all(digest(bins / name) == sha for name, sha in pins.items())
    inputs = {"Statements.lean": "3ab58a3af2384def08e6f71531c33939a83a1408e31ac5b0e75bf4afa488a463",
              "Erdos985/Statement.lean": "7c3fcb8d9e1f042f153313fc16ceb6a9fdfb312ef43a38bc930b7e06aba1b311"}
    for name, source in [("Statements.lean", args.provider_statements),
                         ("Erdos985/Statement.lean", args.erdos_statement)]:
        assert digest(source) == inputs[name]
        dest = build / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, dest)
    for name in ("ProviderPremise.lean", "ChangedThreshold.lean"):
        shutil.copyfile(src / name, build / name)
    base = dict(os.environ, PATH=str(bins) + os.pathsep + os.environ["PATH"], LEAN_NUM_THREADS="1")
    raw = subprocess.check_output([bins / "lake", "env", "printenv", "LEAN_PATH"], cwd=lls, env=base, text=True)
    deps = [str((lls / p).resolve()) for p in raw.strip().split(os.pathsep)]
    env = dict(base, LEAN_PATH=os.pathsep.join([str(build), *deps]))
    def run(label, tool, *parameters, export=None):
        return timed(out, build, env, bins, label, tool, *parameters, export=export)
    for name in ("Statements", "Erdos985/Statement", "ProviderPremise"):
        run(name.replace("/", "-"), "lean", "-o", name + ".olean", name + ".lean")
    try:
        run("changed-threshold", "lean", "ChangedThreshold.lean")
    except ValueError:
        control = read(out / "changed-threshold.json")
        msg = (out / "changed-threshold.log").read_text()
        assert control["exit"] == 1 and "error:" in msg and "pastOne" in msg and "rfl" in msg
    else:
        raise RuntimeError("The altered threshold unexpectedly compiled")
    roots = ["FM06.ProviderPremise.same", "FM06.ProviderPremise.transport"]
    log = (out / "ProviderPremise.log").read_text()
    sets = {name: {x.strip() for x in values.split(",")} for name, values in
            re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]+)\]", log)}
    for name in re.findall(r"'([^']+)' does not depend on any axioms", log):
        sets[name] = set()
    assert set(sets) == set(roots) and all(v <= STANDARD for v in sets.values())
    stream = build / "premise.ndjson"
    export = run("export", "leanexport", "ProviderPremise", "--", *roots, export=stream)
    audit = inspect(stream, export, set.union(*sets.values()))
    lc = run("leanchecker", "leanchecker", "--from-export", stream.name)
    cr = run("conron", "con-ron", "--verified", "--jobs=2", stream.name)
    assert "kernel accepts" in (out / "leanchecker.log").read_text()
    verdict = re.search(r"^con-ron: accepted (\d+) declarations \(--verified\)$",
                        (out / "conron.log").read_text(), re.M)
    assert verdict
    write(out / "result.json", dict(**audit, provider_commit="507a75d91d131d627b380df4e32f6e9fb21dd067",
          input_files=inputs, axiom_readbacks={k: sorted(v) for k, v in sets.items()}, tools=pins,
          changed_threshold_exit=control["exit"], lean=lc["wall_seconds"], conron=cr["wall_seconds"],
          declarations=int(verdict[1])))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("records", "build", "bin", "lls", "provider-statements", "erdos-statement"):
        parser.add_argument("--" + option, type=Path, required=True)
    replay(parser.parse_args())
