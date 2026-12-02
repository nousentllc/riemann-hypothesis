"""Build the original LLS umbrella import and verify the source archive before and after."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import resource
import subprocess
import tarfile
from datetime import datetime, timezone
import time

PIN = "649ccd812871bba1c41e7a9783ac267d4bdce574"
ARCHIVE_SHA = "1ac6632ee3a5d7ad44144540af7f2ab940c47c2e0a034064ad1fa1bcd21feaf2"


def digest(path):
    with path.open("rb") as file:
        return hashlib.file_digest(file, "sha256").hexdigest()


def build(args):
    lls, bins, out = args.lls.resolve(), args.bin.resolve(), args.receipts.resolve()
    out.mkdir(parents=True, exist_ok=True)
    assert digest(args.archive) == ARCHIVE_SHA
    prefix = "lls-grh-" + PIN + "/"
    expected = {}
    with tarfile.open(args.archive) as tar:
        for entry in tar:
            if entry.isreg():
                assert entry.name.startswith(prefix)
                expected[entry.name[len(prefix):]] = hashlib.sha256(tar.extractfile(entry).read()).hexdigest()
    assert len(expected) == 151
    def check_inputs():
        assert all(digest(lls / n) == h for n, h in expected.items())
    def written(target):
        return (lls / ".lake/build/lib/lean" / Path(*target.split("."))).with_suffix(".olean")
    def invoke(name, *args, threads=1):
        cmd = ["lake", "build", *args]
        start = time.monotonic()
        utc = datetime.now(timezone.utc).isoformat()
        before = resource.getrusage(resource.RUSAGE_CHILDREN)
        with (out / (name + ".log")).open("wb") as log:
            done = subprocess.run([bins / cmd[0], *cmd[1:]], cwd=lls, stdout=log, stderr=subprocess.STDOUT,
                                  env=dict(env, LEAN_NUM_THREADS=str(threads)))
        after = resource.getrusage(resource.RUSAGE_CHILDREN)
        result = dict(command=cmd, started_utc=utc, exit=done.returncode,
                      lean_threads=threads, wall_seconds=round(time.monotonic()-start, 3),
                      core_seconds=round(after.ru_utime+after.ru_stime-before.ru_utime-before.ru_stime, 3),
                      log_sha256=digest(out / (name + ".log")))
        (out / (name + ".json")).write_text(json.dumps(result, indent=2) + "\n")
        print(name, result, flush=True)
        return result
    check_inputs()
    assert digest(bins / "lean") == "a4c5d3dfc1672faf014e59bd17724035259ff0d22a4ffbdf5a75e142f564817e"
    env = dict(os.environ, PATH=str(bins) + os.pathsep + os.environ["PATH"], LEAN_NUM_THREADS="1")
    root = "LLS" if args.target == "umbrella" else "LLS.Statement2"
    command = "+" + root + ":olean"
    first = invoke(args.target + "-prebuild", "--no-build", command)
    if args.probe_only:
        return
    if args.native_workers:
        assert args.target == "umbrella" and 1 <= args.native_workers <= 4
        targets = [f"+LLS.Compute.C114_{i}:olean" for i in range(16)]
        native = invoke("native-prerequisites", *targets, threads=args.native_workers)
        if native["exit"]:
            raise RuntimeError("Native prerequisites failed; inspect their separate build log")
    compiled = invoke(args.target, command)
    check_inputs()
    if compiled["exit"]:
        raise RuntimeError("LLS build failed; inspect the retained log")
    cold = invoke(args.target + "-verify", "--no-build", command)
    assert cold["exit"] == 0 and written(root).is_file()
    summary = dict(pin=PIN, source_archive_sha256=ARCHIVE_SHA, source_files_checked_before_and_after=len(expected),
                   lean_sha256=digest(bins/"lean"), lake_sha256=digest(bins/"lake"), lean_threads=1,
                   target=root, before_exit=first["exit"], build=compiled, after_exit=cold["exit"],
                   native_prebuild_workers=args.native_workers,
                   object_bytes=written(root).stat().st_size, object_sha256=digest(written(root)))
    (out / (args.target + "-result.json")).write_text(json.dumps(summary, indent=2) + "\n")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("lls","bin","archive","receipts"):
        p.add_argument("--"+name, type=Path, required=True)
    p.add_argument("--target", choices=["statement","umbrella"], required=True)
    p.add_argument("--probe-only", action="store_true")
    p.add_argument("--native-workers", type=int, default=0)
    build(p.parse_args())
