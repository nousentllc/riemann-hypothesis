"""Check selected FM-06 exports and retain the success or exact expected refusal for each."""
import argparse
import datetime as dt
import hashlib
import json
from pathlib import Path
import re
import subprocess
import time

ROOT = Path(__file__).resolve().parents[1]


def checksum(path):
    with path.open("rb") as src:
        return hashlib.file_digest(src, "sha256").hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--exports", type=Path, required=True, help="Directory holding the streams named in exports.json")
    parser.add_argument("--bin", type=Path, required=True, help="Pinned Darwin Lean 4.36.0 bin directory")
    parser.add_argument("--out", type=Path, required=True, help="New receipt directory")
    parser.add_argument("--target", action="append", help="Default: every export in exports.json")
    parser.add_argument("--checker", choices=["con-ron","leanchecker"], action="append")
    args = parser.parse_args()
    pins = json.loads((ROOT / "records/analytic/toolchain.json").read_text())["sha256"]
    targets = json.loads((ROOT / "reproduction/exports.json").read_text())
    if args.target:
        missing = set(args.target) - {t["id"] for t in targets}
        if missing:
            parser.error(f"Unknown target(s): {sorted(missing)}")
        targets = [t for t in targets if t["id"] in args.target]
    checkers = args.checker or ["con-ron", "leanchecker"]
    for checker in checkers:
        if checksum(args.bin / checker) != pins[checker]:
            parser.error(f"Binary differs from the archived build: {checker}")
    args.out.mkdir(parents=True, exist_ok=False)
    all_match = True
    for target in targets:
        export = args.exports / target["file"]
        if not export.exists() and "legacy_file" in target:
            export = args.exports / target["legacy_file"]
        if export.stat().st_size != target["bytes"] or checksum(export) != target["sha256"]:
            raise ValueError(f"Export differs from archived evidence: {target['id']}")
        for checker in checkers:
            name = target["id"] + "-" + checker
            flags = ["--verified", "--jobs=1"] if checker == "con-ron" else ["--from-export"]
            start = time.monotonic()
            observed_at = dt.datetime.now(dt.timezone.utc).isoformat()
            log = args.out / (name + ".log")
            with log.open("xb") as out:
                code = subprocess.run([str((args.bin / checker).resolve()), *flags, str(export.resolve())],
                                      stdout=out, stderr=subprocess.STDOUT).returncode
            wall = time.monotonic() - start
            message = log.read_text(errors="replace")
            count = None
            if checker == "leanchecker":
                disposition = "accepted"
                matches = code == 0 and "Lean default kernel accepts the solution" in message
            elif target["conron_exit"] == 2:
                disposition = "declined-native-axiom"
                matches = code == 2 and target["conron_diagnostic"] in message
            else:
                disposition = "accepted"
                found = re.search(r"accepted (\d+) declarations \(--verified\)", message)
                count = int(found[1]) if found else None
                matches = code == 0 and count == target["conron_records"]
            receipt = {"target": target["id"], "checker": checker, "flags": flags,
                       "export_sha256": target["sha256"], "binary_sha256": pins[checker],
                       "started_utc": observed_at, "wall_seconds": wall, "exit": code,
                       "expected": disposition, "matched": matches, "declarations_reported": count,
                       "log_sha256": checksum(log)}
            (args.out / (name + ".json")).write_text(json.dumps(receipt, indent=2)+"\n")
            print(name, "matched" if matches else "unexpected", f"{wall:.2f}s", flush=True)
            all_match = all_match and matches
    raise SystemExit(0 if all_match else 1)


if __name__ == "__main__":
    main()
