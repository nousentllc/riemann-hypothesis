"""Archive the exact successful jobs selected by the Wave A review, without replacing assets."""
import json
import os
from pathlib import Path
import re
import sys
import zipfile

from production_sources import REPO, BRANCH, RELEASE, api, draft, get, pages, require
from preserve import append

def run(out):
    require(os.environ["GITHUB_REPOSITORY"] == REPO and os.environ["GITHUB_REF"] == "refs/heads/" + BRANCH, "repository")
    out.mkdir(exist_ok=True)
    draft()
    assets = {v["name"]:v for v in pages(f"releases/{RELEASE}/assets")}
    config = json.loads(Path(__file__).with_name("verified-jobs.json").read_text())
    require(config and len(config)==len({v["artifact"] for v in config}),"duplicate or empty archive plan")
    records = []
    for item in config:
        rid, attempt, name, size = item["run"], item["attempt"], item["name"], item["bytes"]
        require(re.fullmatch(r"fm06-[a-z0-9.-]+", name) and name.endswith(f"-{rid}-{attempt}"),"artifact name")
        runpath = f"actions/runs/{rid}"
        meta = api(runpath + f"/attempts/{attempt}")
        require(meta["status"]=="completed" and meta["conclusion"]=="success" and meta["run_attempt"]==attempt
                and meta["head_sha"]==item["head"] and meta["head_branch"]==BRANCH and meta["path"]==item["workflow"]
                and meta["head_repository"]["full_name"]==REPO and meta["event"]=="push","run provenance")
        jobs = pages(runpath + f"/attempts/{attempt}/jobs","jobs")
        matches = [j for j in jobs if j["id"]==item["job"] and j["name"]==item["job_name"]]
        require(len(matches)==1 and matches[0]["conclusion"]=="success" and matches[0]["run_attempt"]==attempt,
                "accepted job absent")
        a = api(f'actions/artifacts/{item["artifact"]}')
        require(a["name"]==name and a["workflow_run"]["id"]==rid and a["workflow_run"]["head_sha"]==item["head"]
                and a["digest"]=="sha256:"+item["sha256"] and a["size_in_bytes"]==size,"source artifact")
        dest = out/f'{rid}-{a["id"]}-{name}.zip'
        if dest.name in assets:
            existing = assets[dest.name]
            require(existing["digest"]==a["digest"] and existing["size"]==size,"asset conflict")
            get(f'releases/assets/{existing["id"]}',dest,item["sha256"],size)
        else:
            require(not a["expired"],"artifact unavailable")
            get(f'actions/artifacts/{a["id"]}/zip',dest,item["sha256"],size)
        with zipfile.ZipFile(dest) as z:
            require(z.testzip() is None and len(z.namelist())==len(set(z.namelist())),"CRC or duplicate paths")
            require(set(item["must_include"])<=set(z.namelist()),"missing required evidence")
        r = dict(**item,zip_crc="PASS")
        r.update(append(dest, assets))
        records.append(r)
        print("VERIFIED_ZIP",json.dumps(r),flush=True)
        dest.unlink()
    manifest = out/f'wave-a-jobs-{int(os.environ["GITHUB_RUN_ID"])}-{int(os.environ["GITHUB_RUN_ATTEMPT"])}.json'
    manifest.write_text(json.dumps({"scope":"Accepted job archives. A custody receipt alone confers no mathematical status.",
                                    "records":records,"draft":RELEASE},indent=2,sort_keys=True)+"\n")
    receipt = append(manifest, assets)
    draft()
    print("VERIFIED_MANIFEST",json.dumps(receipt))

if __name__ == "__main__":
    run(Path(os.environ["RUNNER_TEMP"])/"wa-archive")
