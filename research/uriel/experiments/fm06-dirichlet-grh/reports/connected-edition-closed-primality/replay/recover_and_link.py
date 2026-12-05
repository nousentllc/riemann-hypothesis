"""Recover the frozen proof, then emit or hash its concatenation with the application suffix."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import threading
import time

BASE_SHA = "622184b4e2dd53b619a7d1ad1e0e6f50b833fafac08a4586c22254d2599d5717"
BASE_SIZE = 62113469673

def save(path, data):
    tmp = path.with_suffix(".partial")
    tmp.write_text(json.dumps(data, indent=2) + "\n")
    tmp.replace(path)

def main(args):
    sys.path.insert(0, str(args.recovery.resolve()))
    from rebuild_applications import decompress, feed_reference, parse_plan
    arc = args.archive.resolve()
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    spans, size = parse_plan(arc / "three-axiom.plan")
    if size != BASE_SIZE:
        raise ValueError("Unexpected recovery plan")
    reader, writer = os.pipe()
    problems = []
    def provide():
        try:
            with os.fdopen(writer, "wb") as fd:
                feed_reference(arc / "provider.ndjson.zst", spans, fd, work)
        except BaseException as e:
            problems.append(e)
    start = time.monotonic()
    sha = hashlib.sha256()
    count = 0
    with decompress(arc / "three-axiom.delta.zst") as delta, subprocess.Popen(
            [str(arc / "proof_delta"), "decode-ordered", f"/dev/fd/{reader}"],
            stdin=delta.stdout, stdout=subprocess.PIPE, pass_fds=(reader,)) as dec:
        os.close(reader)
        delta.stdout.close()
        worker = threading.Thread(target=provide)
        worker.start()
        try:
            while chunk := dec.stdout.read(4 << 20):
                sha.update(chunk)
                if args.emit or args.index:
                    sys.stdout.buffer.write(chunk)
                count += len(chunk)
                if count // (4 << 30) != (count-len(chunk)) // (4 << 30):
                    print("Recovered", count, file=sys.stderr, flush=True)
        finally:
            dec.stdout.close()
            worker.join()
        if dec.wait() or delta.wait() or problems:
            raise RuntimeError(f"Recovery failed: {problems!r}")
    if (count, sha.hexdigest()) != (BASE_SIZE, BASE_SHA):
        raise ValueError("Recovered prefix digest mismatch")
    if args.index:
        sys.stdout.buffer.flush()
        sys.stdout.buffer.close()
        # Python reserves file descriptor 1 when constructing its standard streams.
        os.close(1)
    save(work / "prefix-recovery.json", dict(bytes=count, sha256=sha.hexdigest(),
                                            seconds=time.monotonic()-start))
    if args.wait_suffix:
        end=time.monotonic()+args.wait_suffix
        while not args.suffix.exists() and time.monotonic()<end:
            time.sleep(2)
    if not args.suffix.exists():
        raise SystemExit("Prefix verified. Application suffix is not available.")
    suffix_hash=hashlib.sha256()
    with args.suffix.open("rb") as handle:
        while chunk := handle.read(2 << 20):
            sha.update(chunk)
            suffix_hash.update(chunk)
            if args.emit: sys.stdout.buffer.write(chunk)
            count += len(chunk)
    if args.emit: sys.stdout.buffer.flush()
    save(args.receipt, dict(base_sha256=BASE_SHA, base_bytes=BASE_SIZE,
        suffix_sha256=suffix_hash.hexdigest(), suffix_bytes=count-BASE_SIZE,
        sha256=sha.hexdigest(), bytes=count, seconds=time.monotonic()-start))
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for arg in ("archive","work","recovery","suffix","receipt"):
        p.add_argument("--"+arg,type=Path,required=True)
    mode=p.add_mutually_exclusive_group()
    mode.add_argument("--emit",action="store_true")
    mode.add_argument("--index",action="store_true")
    p.add_argument("--wait-suffix",type=int,default=0)
    main(p.parse_args())
