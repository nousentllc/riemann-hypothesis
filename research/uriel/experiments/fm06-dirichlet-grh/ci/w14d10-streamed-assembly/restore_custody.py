#!/usr/bin/env python3
"""Restore the exact source ZIPs from trusted readback receipts, independently of Actions retention.

Use the ten reviewed CUSTODY_RESULT objects as a JSON array in a trusted local file.
Each object must come from a successful job log or a previously pinned digest ledger.
Restore into a new, empty directory. Requires gh with read access to the private draft.
Never extracts or executes archive members and does not grant proof acceptance.
"""
import argparse
import json
from pathlib import Path
import re
from production_sources import (PARTITION, PIN, RUN, RELEASE, asset_name, draft, get, require)
from preserve import verify


def readback(entry, destination):
    require(entry["readback"] == "PASS" and type(entry["release_asset_id"]) is int
            and entry["release_asset_id"] > 0 and re.fullmatch("[a-f0-9]{64}", entry["sha256"])
            and 0 < entry["bytes"] < 2**31, "asset binding")
    get(f'releases/assets/{entry["release_asset_id"]}',destination,entry["sha256"],entry["bytes"])


def restore(receipts, folder, verify_only=False):
    require(len(receipts) == 10 and {x["shard"] for x in receipts} == set(range(10)), "ten unique shards required")
    draft()
    folder.mkdir(parents=True,exist_ok=False)
    snapshot = None
    records = {}
    for receipt in receipts:
        shard = receipt["shard"]
        require(receipt["status"] == "PASS" and receipt["release"] == RELEASE, "receipt scope")
        dest = folder/f"manifest-{shard}.json"
        readback(receipt["manifest"],dest)
        m = json.loads(dest.read_bytes())
        require((m["run"],m["source_head"],m["release_id"],m["shard"],m["partition_sha256"])
                == (RUN,PIN,RELEASE,shard,PARTITION), "manifest scope")
        batches = m["snapshot_batches"]
        require(batches and batches == sorted(set(batches)) and all(
            type(i) is int and 0 <= i < 100 for i in batches), "batch scope")
        if snapshot is None:
            snapshot = batches
        require(snapshot == batches, "mixed snapshots")
        require(len(m["records"]) == receipt["archives"] and sum(r["bytes"] for r in m["records"])
                == receipt["zip_bytes"], "manifest totals")
        for row in m["records"]:
            i = row["batch"]
            require(i % 10 == shard and i not in records and row["run"] == RUN and row["source_head"] == PIN
                    and row["job_id"] > 0 and row["id"] > 0 and row["run_attempt"] >= 1, "batch provenance")
            require(row["name"] == f'fm06-w14-odd-packed-10m-batch-{i}-{RUN}-{row["run_attempt"]}'
                    and row["digest"] == "sha256:"+row["sha256"] and row["bytes"] == row["size_in_bytes"]
                    and row["release_name"] == asset_name(row), "batch identity")
            records[i] = row
    require(sorted(records) == snapshot, "coverage")
    require(all(len({r[key] for r in records.values()}) == len(records)
                for key in ("release_asset_id","job_id","id")), "reused source identities")
    verified = []
    for i in snapshot:
        row = records[i]
        dest = folder/asset_name(row)
        readback(row,dest)
        proof = verify(dest,i)
        require(all(row[k] == v for k,v in proof.items()), "proof metadata")
        verified.append(dict(batch=i,job_id=row["job_id"],run_attempt=row["run_attempt"],
                             artifact_id=row["id"],release_asset_id=row["release_asset_id"],
                             source_head=PIN,sha256=row["sha256"],bytes=row["bytes"],proof=proof))
        if verify_only:
            dest.unlink()
        print("RESTORED", i, row["sha256"], row["bytes"], flush=True)
    draft()
    summary = dict(status="PASS", scope="Verified draft retrieval only. No kernel acceptance.",
                   run=RUN, source_head=PIN, mode="verify-only" if verify_only else "restore", files=verified, batches=snapshot, zip_bytes=sum(r["bytes"] for r in records.values()))
    (folder/"RESTORE.json").write_text(json.dumps(summary,indent=2)+"\n")
    print(json.dumps(summary))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("trusted_receipts",type=Path)
    p.add_argument("new_directory",type=Path)
    p.add_argument("--verify-only",action="store_true",help="Verify every ZIP, then delete it to bound disk use")
    args = p.parse_args()
    restore(json.loads(args.trusted_receipts.read_bytes()),args.new_directory,args.verify_only)
