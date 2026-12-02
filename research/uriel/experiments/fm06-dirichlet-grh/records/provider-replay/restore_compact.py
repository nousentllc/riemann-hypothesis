"""Restore an exact provider dependency set using verified transparent copies on Darwin."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import fcntl
import gzip
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import time

from provider_restore import LEANTAR, REV, fetch, load, manifest, sha, write


def files(base):
    return {p.relative_to(base).as_posix(): p for p in base.rglob("*") if p.is_file()}


def compare_files(expanded, installed):
    before, after = files(expanded), files(installed)
    if before.keys() != after.keys() or not before:
        raise ValueError("Restored file lists differ")
    matched = []
    for name, source in sorted(before.items()):
        target = after[name]
        info = target.stat()
        digest = sha(source)
        if source.stat().st_size != info.st_size or sha(target) != digest:
            raise ValueError("Restored contents differ for " + name)
        matched.append(dict(file=name, sha256=digest, bytes=info.st_size,
                            expanded_blocks_512=source.stat().st_blocks, installed_blocks_512=info.st_blocks,
                            compressed=bool(info.st_flags & 0x20)))
    return matched


def restore(args):
    if sys.platform != "darwin":
        raise ValueError("This storage experiment uses the Darwin ditto utility")
    w = args.work.resolve()
    output = args.out.resolve()
    output.mkdir(parents=True, exist_ok=True)
    w.mkdir(parents=True,exist_ok=True)
    with (w / "compact-restore.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        return restore_locked(args, w, output)


def restore_locked(args, w, output):
    rows = manifest(args.inputs)
    names = load(args.list)
    if not names or len(names) != len(set(names)) or not set(names) <= rows.keys():
        raise ValueError("Module list must contain unique provider names from the pinned manifest")
    if sha(args.bin / "leantar") != LEANTAR:
        raise ValueError("leantar binary differs from the restored baseline")
    measurements = w / "measurements"
    measurements.mkdir(exist_ok=True)
    (w/"objects").mkdir(exist_ok=True)
    receipts = output / "modules"
    receipts.mkdir(exist_ok=True)
    staging = output / "staging"
    staging.mkdir(exist_ok=True)
    if (output / "result.json").exists():
        raise FileExistsError("This storage experiment already has a terminal result")
    start = time.monotonic()

    def one(module):
        key, archive, digest = rows[module]
        object_dir = w / "objects" / archive[:-5]
        receipt = measurements / (archive + ".json")
        compact = receipts / (archive + ".json")
        if receipt.exists():
            existing = load(receipt)
            if existing["archive_sha256"] != digest or existing["module"] != module:
                raise ValueError("Unexpected prior measurement for " + module)
            for suffix, part in existing["parts"].items():
                p = object_dir / "lib" / (module.split(".")[-1] + suffix)
                if sha(p) != part["sha256"]:
                    raise ValueError("Prior object differs for " + module)
            recovered = load(compact) if compact.is_file() else None
            if recovered:
                for row in recovered["files"]:
                    if sha(object_dir / row["file"]) != row["sha256"]:
                        raise ValueError("Prior compact object differs for " + module)
            return recovered
        with tempfile.TemporaryDirectory(dir=staging, prefix=archive[:-5]+"-") as scratch:
            local = Path(scratch)
            (local / "archives").symlink_to(w / "archives", target_is_directory=True)
            original = fetch(module,(key,archive,digest),args.inputs,local,args.bin,args.fetch)
            expanded = local / "objects" / archive[:-5]
            if object_dir.exists():
                # A previous attempt may have installed the complete directory before writing its receipt.
                pairs = compare_files(expanded,object_dir)
            else:
                clone = local / "compact"
                subprocess.run(["/usr/bin/ditto","--noclone","--hfsCompression",expanded,clone],check=True)
                pairs = compare_files(expanded,clone)
                clone.rename(object_dir)
            evidence = dict(module=module, archive_sha256=digest, files=pairs)
            write(compact,evidence)
            write(receipt,original)
            return evidence

    result_rows = []
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for result in pool.map(one,names):
            if result is not None:
                result_rows.append(result)
    result_rows.sort(key=lambda r:r["module"])
    inventory = output / "matched-file-inventory.jsonl.gz"
    with inventory.open("wb") as f, gzip.GzipFile(filename="", mode="wb",fileobj=f,mtime=0) as gz:
        for row in result_rows:
            gz.write((json.dumps(row,sort_keys=True,separators=(",",":"))+"\n").encode())
    pairs = [entry for row in result_rows for entry in row["files"]]
    record = dict(provider=REV,module_list_sha256=sha(args.list),module_count=len(names),
                  paired_modules=len(result_rows),reused_modules=len(names)-len(result_rows),
                  matched_files=len(pairs),transparent_compressed_files=sum(p["compressed"] for p in pairs),
                  logical_bytes=sum(p["bytes"] for p in pairs),
                  expanded_allocated_bytes=512*sum(p["expanded_blocks_512"] for p in pairs),
                  installed_allocated_bytes=512*sum(p["installed_blocks_512"] for p in pairs),
                  inventory_sha256=sha(inventory),leantar_sha256=LEANTAR,ditto_sha256=sha(Path("/usr/bin/ditto")),
                  workers=args.jobs,wall_seconds=round(time.monotonic()-start,3),
                  scope="Paired data-file allocation reported by Darwin stat. Directory metadata, snapshots, archives and swap are outside the measurement.")
    write(output/"result.json",record)
    return record


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("work","inputs","bin","list","out"):
        parser.add_argument("--"+name,required=True,type=Path)
    parser.add_argument("--jobs",type=int,default=4)
    parser.add_argument("--fetch",action="store_true")
    a=parser.parse_args()
    a.inputs=a.inputs.resolve()
    a.bin=a.bin.resolve()
    print(json.dumps(restore(a),indent=2))
