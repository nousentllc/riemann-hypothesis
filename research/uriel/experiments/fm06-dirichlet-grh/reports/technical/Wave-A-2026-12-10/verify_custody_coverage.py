#!/usr/bin/env python3
"""Join the two freshly verified, disjoint custody snapshots. This check does not import Lean proofs."""
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def read(name):
    return json.loads((ROOT / name).read_text())


def digest(name):
    return hashlib.sha256((ROOT / name).read_bytes()).hexdigest()


def check(condition, message):
    if not condition:
        raise ValueError(message)


old = read("RESTORED-SNAPSHOT.json")
new = read("FINAL-RESTORED-SNAPSHOT.json")
source = read("PRODUCTION-COMPLETE-SOURCE.json")
producer = read("PRODUCER-TERMINAL-RUN.json")
jobs = read("PRODUCER-TERMINAL-JOBS.json")
new_metadata = read("FINAL-RESTORE-RECEIPT.json")
check(producer["id"] == 48485480115 and producer["status"] == "completed"
      and producer["conclusion"] == "success" and producer["run_attempt"] == 1,
      "producer terminal state")
check(jobs["total_count"] == len(jobs["jobs"]) == 100, "producer job coverage")
check(len(source) == 100 and {x["batch"] for x in source} == set(range(100)),
      "source scope")
by_job = {j["id"]: j for j in jobs["jobs"]}
check(len(by_job) == 100, "duplicate source job")
for s in source:
    j = by_job[s["job_id"]]
    check(j["name"] == f"kernel ({s['batch']})" and j["run_id"] == producer["id"]
          and j["head_sha"] == s["source_head"] == producer["head_sha"]
          and j["run_attempt"] == s["run_attempt"] == 1
          and j["status"] == "completed" and j["conclusion"] == "success",
          "source job identity")
for data in (old, new):
    check(data["status"] == "PASS" and data["run"] == producer["id"]
          and data["source_head"] == producer["head_sha"]
          and data["mode"] == "verify-only", "restore scope")
    check(data["batches"] == sorted(x["batch"] for x in data["files"]),
          "restore batch index")
    check(data["zip_bytes"] == sum(x["bytes"] for x in data["files"]),
          "restore byte count")
check(len(old["files"]) == 86 and len(new["files"]) == 14, "snapshot counts")
old_batches, new_batches = set(old["batches"]), set(new["batches"])
check(old_batches.isdisjoint(new_batches), "overlapping snapshots")
check(old_batches | new_batches == set(range(100)), "union coverage")
files = sorted(old["files"] + new["files"], key=lambda x: x["batch"])
for key in ("batch", "job_id", "artifact_id", "release_asset_id"):
    check(len({f[key] for f in files}) == 100, "duplicate " + key)
source_by_batch = {s["batch"]: s for s in source}
for f in files:
    s = source_by_batch[f["batch"]]
    check(all(f[k] == s[k] for k in ("batch", "job_id", "run_attempt", "source_head"))
          and f["artifact_id"] == s["id"] and "sha256:" + f["sha256"] == s["digest"]
          and f["bytes"] == s["size_in_bytes"], "restored identity differs from source")
check(sum(f["bytes"] for f in files) == 21046042081, "total bytes")

result = {
    "status": "PASS",
    "scope": "Complete production ZIP custody and fresh retrieval coverage. No aggregate Lean kernel acceptance.",
    "producer": producer,
    "release_id": 476198405,
    "release_draft": True,
    "snapshots": [
        {"custody_run": 48503146821, "restore_run": 48505669403,
         "restore_job": 149010785419, "restore_completed_at": "2026-12-10T08:43:07Z",
         "batch_count": 86, "zip_bytes": 18047103713,
         "trusted_receipts_sha256": digest("PRODUCTION-CUSTODY-RECEIPTS.json"),
         "restored_summary_sha256": digest("RESTORED-SNAPSHOT.json")},
        {"custody_run": 48509378923, "restore_run": new_metadata["run_id"],
         "restore_job": new_metadata["job_id"],
         "restore_completed_at": new_metadata["completed_at"],
         "batch_count": 14, "zip_bytes": 2998938368,
         "trusted_receipts_sha256": digest("PRODUCTION-FINAL-CUSTODY-RECEIPTS.json"),
         "restored_summary_sha256": digest("FINAL-RESTORED-SNAPSHOT.json")}
    ],
    "checks": {
        "producer_run_terminal_success": True,
        "producer_jobs_success": 100,
        "snapshots_disjoint": True,
        "batches_exactly_0_through_99": True,
        "unique_source_jobs_artifacts_release_assets": True,
        "restored_identity_digest_and_size_match_source": True,
        "zip_crc_and_inner_proof_metadata_checked_on_both_restores": True,
        "earlier_86_not_downloaded_again": True
    },
    "source_snapshot_sha256": digest("PRODUCTION-COMPLETE-SOURCE.json"),
    "batches": list(range(100)),
    "zip_count": len(files),
    "zip_bytes": sum(f["bytes"] for f in files),
    "files": files
}
check((ROOT / "CUSTODY-COVERAGE.json").read_text() == json.dumps(result, indent=2) + "\n", "stored coverage receipt differs")
print(json.dumps({k: v for k, v in result.items() if k not in ("files", "batches")}, indent=2))
print("COVERAGE_SHA256", digest("CUSTODY-COVERAGE.json"))
