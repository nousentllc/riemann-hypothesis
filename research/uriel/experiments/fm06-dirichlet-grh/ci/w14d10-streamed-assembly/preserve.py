"""W14D.9 custody. Never executes downloaded data, overwrites assets or publishes."""
import json
import os
from pathlib import Path, PurePosixPath
import subprocess
import sys
import zipfile

from production_sources import (REPO, RUN, PIN, RELEASE, PARTITION, asset_name,
                                draft, fetch_zip, get, inventory, pages, require, sha)


def verify(path, i):
    with zipfile.ZipFile(path) as z:
        names = z.namelist()
        require(len(names) == len(set(names)) and all(
            not PurePosixPath(n).is_absolute() and ".." not in PurePosixPath(n).parts for n in names),
            "archive paths")
        require(z.testzip() is None, "ZIP CRC")
        import hashlib
        require(hashlib.sha256(z.read("common/partition.csv")).hexdigest() == PARTITION, "partition")
        require(json.loads(z.read("common/packed-verdict.json"))["status"] == "PASS", "packed result")
        b = json.loads(z.read("batch/verdict.json"))
        lo, hi = 3+9999998*i//100, 2+9999998*(i+1)//100
        root = f"FM06.OddScale.B10000000Y167Batch{i:03d}.excluded"
        require((b["status"],b["batch"],b["B"],b["y"],b["lo"],b["hi"],b["root"])
                == ("PASS",i,10000000,167,lo,hi,root), "batch verdict")
        require(set(b["roots"]) == {root} and set(b["roots"][root]) <= {"Classical.choice","Quot.sound","propext"},
                "batch axioms")
        for k in range(i*10, i*10+10):
            v = json.loads(z.read(f"groups/g{k:04d}/verdict.json"))
            require(v["status"] == "PASS" and v["plan"]["k"] == k, "group verdict")
        require(sum(n.endswith(".olean") for n in names) == 21, "compiled modules")
        return dict(lo=lo, hi=hi, root=root, olean_sha256=b["olean_sha256"])


def append(path, assets):
    digest, size = sha(path), path.stat().st_size
    require(0 < size < 2**31, "asset size")
    name = path.name
    draft()
    asset = assets.get(name)
    if asset is None:
        # POST a new, deterministic name. No PUT, PATCH, DELETE, --clobber or release creation.
        target = f"https://uploads.github.com/repos/{REPO}/releases/{RELEASE}/assets?name={name}"
        resp = subprocess.check_output(
            ["curl","--fail-with-body","--silent","--show-error","--header","@-",
             "--header","Content-Type: application/octet-stream","--data-binary","@"+str(path),target],
            input=("Authorization: Bearer "+os.environ["GH_TOKEN"]+"\n").encode())
        asset = json.loads(resp)
    require(asset["name"] == name and asset["size"] == size and asset["state"] == "uploaded"
            and asset["digest"] == "sha256:" + digest, "mismatched existing asset or upload")
    copy = path.with_suffix(".readback")
    get(f'releases/assets/{asset["id"]}', copy, digest, size)
    copy.unlink()
    return dict(release_asset_id=asset["id"],release_name=name,sha256=digest,bytes=size,readback="PASS")


def main():
    out = Path(os.environ["RUNNER_TEMP"])/"w14d9-receipts"
    out.mkdir(exist_ok=True)
    if sys.argv[1] == "plan":
        selected = list(inventory().values())
        require(selected, "no successful jobs")
        payload = json.dumps(selected,separators=(",",":"))
        with open(os.environ["GITHUB_OUTPUT"],"a") as f:
            print("selected="+payload,file=f)
        print(f"Snapshot: {len(selected)}/100 successful batch jobs; custody only")
        return
    shard = int(sys.argv[1])
    require(0 <= shard < 10, "invalid shard")
    source = json.loads(os.environ["SELECTED"])
    current = inventory()
    require(all(a == current.get(a["batch"]) for a in source), "source changed since snapshot")
    draft()
    assets = {v["name"]:v for v in pages(f"releases/{RELEASE}/assets")}
    rows = []
    for a in source:
        if a["batch"] % 10 != shard:
            continue
        path = out/asset_name(a)
        if path.name in assets:
            v = assets[path.name]
            require(v["digest"] == a["digest"] and v["size"] == a["size_in_bytes"], "existing conflict")
            get(f'releases/assets/{v["id"]}', path, a["digest"][7:], a["size_in_bytes"])
        else:
            fetch_zip(a, path)
        proof = verify(path, a["batch"])
        row = {**a,**proof,**append(path,assets), "zip_crc":"PASS"}
        path.unlink()
        rows.append(row)
        print("Archived",json.dumps(row,sort_keys=True),flush=True)
    name = f'w14d9-{RUN}-manifest-{int(os.environ["GITHUB_RUN_ID"])}-{int(os.environ["GITHUB_RUN_ATTEMPT"])}-shard{shard}.json'
    manifest = out/name
    manifest.write_text(json.dumps(dict(run=RUN,source_head=PIN,release_id=RELEASE,shard=shard,
        snapshot_batches=[a["batch"] for a in source],partition_sha256=PARTITION,records=rows,
        scope="ZIP preservation and readback for successful jobs only. No aggregate proof or replay claim."),
        indent=2,sort_keys=True)+"\n")
    receipt = append(manifest,assets)
    draft()
    summary = dict(status="PASS",shard=shard,archives=len(rows),zip_bytes=sum(v["bytes"] for v in rows),
                   manifest=receipt,release=RELEASE)
    (out/f"verdict-{shard}.json").write_text(json.dumps(summary,indent=2)+"\n")
    print("CUSTODY_RESULT",json.dumps(summary))


if __name__ == "__main__":
    main()
