"""Build the conditional consequences and verify the substitution's trust boundary."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import time

from audit_stream import STANDARD, inspect


OLD = "FM06.LowerFinal4"
NEW = "FM06.Chunk0.Consumers"
MEMBERS = ("finite", "bach", "miller")
ROOTS = [f"{NEW}.{name}" for name in MEMBERS[1:]]
SUPPORT = (
    "FM06.Chunk0.chunk0_checked",
    "FM06.Chunk0.good2_below131072",
    "FM06.Chunk0.compact_iff_tail32803",
    "FM06.Chunk0.Alternate.chunk0_iff_tail1024",
)
NATIVE = {f"LLS.chunk2_ok_{n}._native.native_decide.ax_1_1" for n in (1, 2, 3)}
REMOVED = "LLS.chunk2_ok_0._native.native_decide.ax_1_1"


def write_json(path, payload):
    path.write_text(json.dumps(payload, indent=2) + "\n")


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def axiom_delta(log):
    observed = {
        name: {entry.strip() for entry in body.split(",")}
        for name, body in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]+)\]", log)
    }
    assert observed[f"{NEW}.chunk0_original_type"] == STANDARD
    delta = {}
    for member in MEMBERS:
        before = observed[f"{OLD}.{member}"]
        after = observed[f"{NEW}.{member}"]
        assert before == STANDARD | NATIVE | {REMOVED}, (member, before)
        assert after == STANDARD | NATIVE, (member, after)
        delta[member] = dict(before=sorted(before), after=sorted(after),
                             removed=sorted(before - after), added=sorted(after - before))
    return delta


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build", type=Path)
    parser.add_argument("--bin", type=Path, required=True)
    parser.add_argument("--lls", type=Path, required=True)
    parser.add_argument("--support", action="append", type=Path, required=True)
    args = parser.parse_args()
    build, bindir, lls = (path.resolve() for path in (args.build, args.bin, args.lls))
    build.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, LEAN_NUM_THREADS="1",
               PATH=os.pathsep.join((str(bindir), os.environ["PATH"])))
    version = subprocess.check_output([bindir / "lean", "--version"], env=env, text=True).strip()
    assert "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" in version
    pinned = subprocess.check_output([bindir / "lake", "env", "printenv", "LEAN_PATH"],
                                     cwd=lls, env=env, text=True).strip().split(os.pathsep)
    env["LEAN_PATH"] = os.pathsep.join(map(str, [build, *(p.resolve() for p in args.support),
                                               *(lls / p for p in pinned)]))
    write_json(build / "environment.json", dict(
        lean=version, threads=1, system=platform.system(), architecture=platform.machine(),
        tools={tool: digest(bindir / tool) for tool in ("lean", "leanexport", "leanchecker", "con-ron")},
    ))

    def run(label, tool, *arguments, stream_name=None, expected_exit=0):
        log = build / f"{label}.log"
        command = [tool, *arguments]
        started = time.monotonic()
        utc = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
        with log.open("wb") as errors:
            if stream_name:
                with (build / stream_name).open("wb") as stream:
                    status = subprocess.run([bindir / tool, *arguments], cwd=build, env=env,
                                            stdout=stream, stderr=errors).returncode
            else:
                status = subprocess.run([bindir / tool, *arguments], cwd=build, env=env,
                                        stdout=errors, stderr=subprocess.STDOUT).returncode
        receipt = dict(label=label, command=command, exit=status, started_utc=utc,
                       wall_seconds=round(time.monotonic() - started, 3), log_sha256=digest(log))
        if stream_name:
            stream_path = build / stream_name
            receipt.update(stream_sha256=digest(stream_path), stream_bytes=stream_path.stat().st_size)
        write_json(build / f"{label}.json", receipt)
        print(json.dumps(receipt), flush=True)
        if status != expected_exit:
            raise RuntimeError(f"{label} exited {status}, expected {expected_exit}")
        return receipt, log.read_text()

    module = "Chunk0Consumers"
    source = Path(__file__).with_name(f"{module}.lean")
    if source != build / source.name:
        shutil.copyfile(source, build / source.name)
    _, elaboration = run(module, "lean", "-o", f"{module}.olean", source.name)
    write_json(build / "axiom-delta.json", axiom_delta(elaboration))
    stream = "chunk0_conditional.ndjson"
    export, _ = run("export_conditional", "leanexport", module, "--", *ROOTS, stream_name=stream)
    selected = {**export, "command": [*export["command"], *SUPPORT]}
    audit = inspect(build / stream, selected, STANDARD | NATIVE)
    write_json(build / "link-audit.json", dict(
        stream_sha256=audit["sha256"],
        supporting_proofs={name: audit["roots"][name] for name in SUPPORT},
    ))
    audit["roots"] = {name: audit["roots"][name] for name in ROOTS}
    write_json(build / "stream-audit.json", audit)
    _, refusal = run("conron_conditional", "con-ron", "--verified", "--jobs=1",
                    "--progress=5000", stream, expected_exit=2)
    first = re.escape("LLS.chunk2_ok_1._native.native_decide.ax_1_1")
    assert re.search(rf"declined: non-standard axiom \[at axiom {first}, fold position \d+\]", refusal)
    _, acceptance = run("leanchecker_conditional", "leanchecker", "--from-export", stream)
    assert "Lean default kernel accepts the solution" in acceptance


if __name__ == "__main__":
    main()
