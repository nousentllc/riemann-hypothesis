"""Rebuild and independently check the two 2-adic CRT proof probes."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import time

from audit_stream import inspect


ROOTS = [
    "FM06.Chunk0.CRT.reaches_of_half_order_tests",
    "FM06.Chunk0.EvenProbe.local15360",
    "FM06.Chunk0.EvenProbe.local107520",
    "FM06.Chunk0.EvenProbe.Q15360.fallback",
    "FM06.Chunk0.EvenProbe.Q107520.fallback",
]


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build", type=Path)
    parser.add_argument("receipts", type=Path)
    parser.add_argument("--bin", type=Path, required=True)
    parser.add_argument("--lls", type=Path, required=True)
    parser.add_argument("--support", type=Path, action="append", required=True)
    args = parser.parse_args()
    build, receipts, bin_dir, lls = (
        value.resolve() for value in (args.build, args.receipts, args.bin, args.lls)
    )
    build.mkdir(parents=True, exist_ok=True)
    receipts.mkdir(parents=True, exist_ok=True)

    env = {**os.environ, "PATH": f"{bin_dir}{os.pathsep}{os.environ['PATH']}", "LEAN_NUM_THREADS": "1"}
    version = subprocess.check_output([bin_dir / "lean", "--version"], env=env, text=True).strip()
    if "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" not in version:
        raise ValueError(f"Expected the pinned Lean compiler, got {version}")
    lake_path = subprocess.check_output([bin_dir / "lake", "env", "printenv", "LEAN_PATH"], cwd=lls, env=env, text=True).strip()
    env["LEAN_PATH"] = os.pathsep.join([str(build), *(str(path.resolve()) for path in args.support),
                                        *(str(lls / path) for path in lake_path.split(os.pathsep))])
    tools = ["lean", "leanexport", "leanchecker", "con-ron"]
    (receipts / "environment.json").write_text(json.dumps({
        "lean": version,
        "threads": 1,
        "tools": {tool: digest(bin_dir / tool) for tool in tools},
    }, indent=2) + "\n")

    def measured(label, tool, *arguments, stream=None):
        log = receipts / f"{label}.log"
        stamp = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
        start = time.monotonic()
        with log.open("wb") as log_out:
            if stream is None:
                result = subprocess.run([bin_dir / tool, *arguments], cwd=build, env=env,
                                        stdout=log_out, stderr=subprocess.STDOUT)
            else:
                with stream.open("wb") as output:
                    result = subprocess.run([bin_dir / tool, *arguments], cwd=build, env=env,
                                            stdout=output, stderr=log_out)
        row = {
            "label": label, "command": [tool, *arguments], "started_utc": stamp,
            "exit": result.returncode, "wall_seconds": round(time.monotonic() - start, 3),
            "log_sha256": digest(log),
        }
        if stream is not None:
            row.update(stream_sha256=digest(stream), stream_bytes=stream.stat().st_size)
        (receipts / f"{label}.json").write_text(json.dumps(row, indent=2) + "\n")
        print(json.dumps(row), flush=True)
        result.check_returncode()
        return row

    for module in ("Chunk0EvenOrder", "Chunk0EvenProbe"):
        source = Path(__file__).parent / f"{module}.lean"
        target = build / source.name
        if source.resolve() != target:
            shutil.copyfile(source, target)
        measured(module, "lean", "-o", f"{module}.olean", target.name)

    stream = build / "chunk0_even_probe.ndjson"
    row = measured("export_even", "leanexport", "Chunk0EvenProbe", "--", *ROOTS, stream=stream)
    (receipts / "stream-audit.json").write_text(json.dumps(inspect(stream, row), indent=2) + "\n")
    measured("leanchecker_even", "leanchecker", "--from-export", stream.name)
    measured("conron_even", "con-ron", "--verified", "--jobs=1", "--progress=4000", stream.name)


if __name__ == "__main__":
    main()
