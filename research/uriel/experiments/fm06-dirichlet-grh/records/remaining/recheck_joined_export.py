"""Replay both pinned kernels sequentially on the already audited joined export."""
import argparse
import fcntl
import os
from pathlib import Path
import re
import shutil

from audit_remaining import CONSUMER_SUPPORT, STANDARD, audit_pair, receipt
from replay_remaining import digest, read, timed, write


def replay(stream, bins, evidence, pins, workers=3, lean_first=False):
    stream, bins, evidence = stream.resolve(strict=True), bins.resolve(strict=True), evidence.resolve(strict=True)
    export, _ = receipt(evidence, "export")
    audit = read(evidence / "stream-audit.json")
    roots = [f"FM06.FinalFinite.{name}" for name in ("bach", "miller", "finite")]
    assert set(export["command"][3:]) == set(roots)
    assert set(audit["axiom_declarations"]) == STANDARD
    assert set(audit["roots"]) == set(roots) | set(CONSUMER_SUPPORT)
    assert stream.stat().st_size == audit["bytes"] == export["stream_bytes"]
    assert digest(stream) == audit["sha256"] == export["stream_sha256"]
    fingerprints = read(pins)["binaries"]
    assert read(evidence / "environment.json")["tools"] == fingerprints
    environment = dict(os.environ, LEAN_NUM_THREADS="1")
    checks = [
        ("conron", "con-ron", "--verified", f"--jobs={workers}", "--progress=1000"),
        ("leanchecker", "leanchecker", "--from-export"),
    ]
    if lean_first:
        checks.reverse()
    for key, tool, *flags in checks:
        assert digest(bins / tool) == fingerprints[tool]
        command = [tool, *flags, stream.name]
        description = evidence / f"{key}.json"
        log = evidence / f"{key}.log"
        previous = read(description) if description.is_file() else {}
        if (previous.get("exit") == 0 and previous.get("command") == command and
                previous.get("stream_sha256") == audit["sha256"]):
            receipt(evidence, key)
            continue
        # Retain interrupted, failed, or earlier unbound receipts before retrying.
        if log.exists() or description.exists():
            backup = evidence / "previous-attempts" / key
            for path in (log, description):
                if path.is_file():
                    backup.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(path, backup / (digest(path) + path.suffix))
        record = timed(evidence, stream.parent, environment, bins, key, *command)
        record["stream_sha256"] = audit["sha256"]
        write(description, record)
    ron, output = receipt(evidence, "conron")
    lean, _ = receipt(evidence, "leanchecker")
    match = re.search(r"^con-ron: accepted (\d+) declarations \(--verified\)$", output, re.M)
    assert match
    result = dict(**audit, lean=lean["wall_seconds"], conron=ron["wall_seconds"], declarations=int(match[1]))
    audit_pair(evidence, result, roots, CONSUMER_SUPPORT)
    write(evidence / "result.json", result)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for argument in ("stream", "bin", "evidence", "pins"):
        parser.add_argument("--" + argument, type=Path, required=True)
    parser.add_argument("--workers",choices=[1,2,3],type=int,default=3)
    parser.add_argument("--lean-first",action="store_true")
    args = parser.parse_args()
    with (args.evidence / ".sequential-replay.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        replay(args.stream, args.bin, args.evidence, args.pins, args.workers, args.lean_first)
