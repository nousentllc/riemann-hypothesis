#!/usr/bin/env python3
"""Update one status from its real receipt; never synthesize an acceptance."""
import argparse
from datetime import datetime, timezone
import json
from pathlib import Path
import shutil

import build_report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("study", choices=("finite", "tail", "full_composition", "small_replay",
                                          "lls_source", "lls_bridge", "conductor_budget", "grh_composition", "negative_shift_estimates", "cleanup"))
    parser.add_argument("--status", required=True,
                        choices=("PASS", "PENDING", "FAIL", "INCOMPLETE", "CANCELLED", "NOT_ACCEPTED"))
    parser.add_argument("--receipt", type=Path)
    parser.add_argument("--run-id", type=int)
    parser.add_argument("--source-commit")
    parser.add_argument("--artifact-id", type=int)
    parser.add_argument("--artifact-bytes", type=int)
    parser.add_argument("--artifact-sha256")
    parser.add_argument("--note")
    args = parser.parse_args()
    inputs = build_report.HERE / "resultsinputs.json"
    data = json.loads(inputs.read_text())
    study = data["studies"][args.study]
    previous = dict(study)
    study["status"] = args.status
    for name in ("run_id", "source_commit", "artifact_id", "artifact_bytes", "artifact_sha256", "note"):
        value = getattr(args, name)
        if value is not None:
            study[name] = value
    if args.receipt is not None:
        source = args.receipt.resolve()
        if not source.is_file():
            raise ValueError("receipt file does not exist: " + str(source))
        destination = build_report.HERE / "receipts" / args.study / source.name
        destination.parent.mkdir(parents=True, exist_ok=True)
        if source != destination:
            shutil.copyfile(source, destination)
        study["receipt_path"] = str(destination.relative_to(build_report.HERE))
        if args.study == "small_replay":
            for filename in ("roots.txt", "export-inventory.json"):
                associated = source.parent / filename
                if associated != destination.parent / filename:
                    shutil.copyfile(associated, destination.parent / filename)
    if args.status == "PASS" and not study.get("receipt_path"):
        raise ValueError("PASS needs --receipt or an existing matching receipt")
    build_report.validate(data)
    if previous != study:
        data.setdefault("status_updates", []).append({
            "study": args.study,
            "at_utc": datetime.now(timezone.utc).isoformat(timespec="seconds").replace("+00:00", "Z"),
            "previous": previous,
            "new_status": args.status,
        })
    inputs.write_text(json.dumps(data, indent=2) + "\n")
    print(json.dumps({"status": "UPDATED", "study": args.study, "verdict": args.status,
                      "next": "python3 build_report.py --compile --stamp-now"}))


if __name__ == "__main__":
    main()
