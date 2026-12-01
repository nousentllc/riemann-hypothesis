"""Rebuild and independently check the first 1021 singleton rows."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import time

from audit_stream import inspect


ROOTS = [
    "low_good2", "go_low", "go_low_neg", "chunk0_iff_tail1024",
    "chunk0_good2_of_tail1024", "low_blockOK", "prefix_blockOK", "go_prefix",
    "go_prefix_neg", "checkChunk_clipped_false", "chunk0_iff_tail",
]


def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ["build", "pins", "receipts"]:
        parser.add_argument(name, type=Path)
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument("--conron-jobs", type=int, default=4)
    parser.add_argument("--bin", type=Path)
    parser.add_argument("--lls", type=Path)
    parser.add_argument("--prefix-source", type=Path)
    parser.add_argument("--records", type=Path)
    args = parser.parse_args()
    build = args.build.resolve()
    pins = args.pins.resolve()
    receipts = args.receipts.resolve()
    receipts.mkdir(parents=True, exist_ok=True)
    bindir = args.bin.resolve() if args.bin else pins / "lean-4.36.0-darwin_aarch64/bin"
    lls = args.lls.resolve() if args.lls else pins / "lls-grh-649ccd812871bba1c41e7a9783ac267d4bdce574"
    env = dict(os.environ, PATH=str(bindir) + os.pathsep + os.environ["PATH"],
               LEAN_NUM_THREADS="1")
    version = subprocess.check_output([bindir / "lean", "--version"], text=True, env=env).strip()
    assert "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" in version
    path = subprocess.check_output([bindir / "lake", "env", "printenv", "LEAN_PATH"],
                                   cwd=lls, env=env, text=True).strip()
    env["LEAN_PATH"] = os.pathsep.join([str(build)] + [str(lls / p) for p in path.split(os.pathsep)])

    def run(label, tool, *command, output=None):
        log = receipts / f"{label}.log"
        started = time.monotonic()
        timestamp = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
        with log.open("wb") as stream:
            stdout = output.open("wb") if output else stream
            try:
                code = subprocess.run([bindir / tool, *command], cwd=build, env=env, stdout=stdout,
                                      stderr=stream).returncode
            finally:
                if output:
                    stdout.close()
        row = dict(label=label, command=[tool, *map(str, command)], started_utc=timestamp,
                   exit=code, wall_seconds=round(time.monotonic() - started, 3),
                   log_sha256=sha(log))
        if output:
            row.update(stream_sha256=sha(output), stream_bytes=output.stat().st_size)
        (receipts / f"{label}.json").write_text(json.dumps(row, indent=2) + "\n")
        print(json.dumps(row), flush=True)
        if code:
            raise RuntimeError(f"{label} failed, exit {code}")
        return row

    def compile_module(module):
        source = Path(*module.split(".")).with_suffix(".lean")
        run(module, "lean", "-o", source.with_suffix(".olean"), source)

    if args.prefix_source:
        if not args.records:
            parser.error("--prefix-source requires --records")
        build.mkdir(parents=True, exist_ok=False)
        shutil.copytree(args.prefix_source.resolve(), build / "Chunk0")
        for module, location, expected in (
            ("BFSComplete", "chunk11", "ffe8bd6ef39e53cbd688fa87a47e39b88501788e55e8a3a7a61b1fb96da27c74"),
            ("ChunkTools", "uniform", "6ca95ac2dfa1acdb80b88597a6376e9575beca7ac8377963c1833abfcf31e3ab"),
        ):
            source = args.records / location / f"{module}.lean"
            assert sha(source) == expected, source
            shutil.copyfile(source, build / source.name)
        for name in ("BFSComplete", "ChunkTools", "Chunk0.Mask", "Chunk0.RowCheck", "Chunk0.XTable",
                     "Chunk0.Rows", "Chunk0.Prefix", "Chunk0.Good2", "Chunk0.TailCheck"):
            compile_module(name)

    modules = [f"Chunk0.Tail.S{i}" for i in range(30)]
    missing = [name for name in modules
               if not (build / Path(*name.split(".")).with_suffix(".olean")).is_file()]
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        list(pool.map(compile_module, missing))
    for name in ("Chunk0.Tail.All", "Chunk0.TailChunk", "Chunk0.Good2Low"):
        compile_module(name)
    export = build / "chunk0_low_replay.ndjson"
    receipt = run("export_low", "leanexport", "Chunk0.Good2Low", "--",
                  *[f"FM06.Chunk0.{name}" for name in ROOTS], output=export)
    (receipts / "stream-audit.json").write_text(json.dumps(inspect(export, receipt), indent=2) + "\n")
    run("conron_low", "con-ron", "--verified", f"--jobs={args.conron_jobs}", "--progress=400",
        export.name)


if __name__ == "__main__":
    main()
