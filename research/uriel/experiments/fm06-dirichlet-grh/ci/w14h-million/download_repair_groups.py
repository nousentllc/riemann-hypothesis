#!/usr/bin/env python3
"""Fetch the previously fresh-compiled groups, check provider ZIP digest,
source run identity and all upstream kernel conclusions, and restore the
original directory naming expected by the accepted assemblers."""
import hashlib, json, os, pathlib, subprocess, sys, zipfile
repo=os.environ["GITHUB_REPOSITORY"]; assert repo=="nousentllc/riemann-hypothesis"
key,out=sys.argv[1:3]; out=pathlib.Path(out); out.mkdir(parents=True,exist_ok=True)
cfg=next(c for c in json.load(open(pathlib.Path(__file__).with_name("repair-runs.json"))) if c["key"]==key)
run=cfg["run"]
def gh(*a): return json.loads(subprocess.check_output(["gh",*a],text=True))
def pages(endpoint,k):return [x for p in gh("api","--paginate","--slurp",endpoint+"?per_page=100") for x in p[k]]
meta=gh("api",f"repos/{repo}/actions/runs/{run}")
assert meta["head_sha"]=="d22f265883f941319787c33ae4eb78e1a727817e" and meta["head_branch"]=="experiments/fm06-w07-formal-closure" and meta["status"]=="completed" and meta["conclusion"]=="success"
jobs=pages(f"repos/{repo}/actions/runs/{run}/jobs","jobs")
group=[j for j in jobs if j["name"].startswith("kernel")]
assert len(group)==cfg["expect"]+(1 if key=="20k" else 0) and all(j["conclusion"]=="success" for j in group)
arts=pages(f"repos/{repo}/actions/runs/{run}/artifacts","artifacts")
chosen=[a for a in arts if a["name"].startswith(cfg["fresh"]+cfg["scope"]) and "-assembly-" not in a["name"] and a["name"].endswith(f"-{run}-1")]
assert len(chosen)==cfg["expect"],(key,len(chosen))
records=[]
for a in chosen:
    path=out/(str(a["id"])+".zip")
    assert not a["expired"] and a["digest"].startswith("sha256:")
    subprocess.run(["curl","--retry","3","-fsSL","-H","Authorization: Bearer "+os.environ["GH_TOKEN"],a["archive_download_url"],"-o",str(path)],check=True)
    with path.open("rb") as f: sha=hashlib.file_digest(f,"sha256").hexdigest()
    assert a["digest"]=="sha256:"+sha and a["size_in_bytes"]==path.stat().st_size
    name=cfg["old"]+a["name"][len(cfg["fresh"]):]
    assert pathlib.Path(name).name==name
    dest=out/name;dest.mkdir()
    with zipfile.ZipFile(path) as z:
        for f in z.infolist():
            q=pathlib.PurePosixPath(f.filename)
            assert not q.is_absolute() and ".." not in q.parts and not (f.external_attr>>16 & 0o170000)==0o120000
        assert z.testzip() is None
        z.extractall(dest)
    subprocess.run(["sha256sum","-c","SHA256SUMS"],cwd=dest,check=True,stdout=subprocess.DEVNULL)
    records.append({"artifact_id":a["id"],"source_name":a["name"],"normalized_directory":name,"sha256":sha,"bytes":a["size_in_bytes"]})
    path.unlink()
(out/"download-receipt.json").write_text(json.dumps({"source_run":run,"source_head":meta["head_sha"],"source_conclusion":meta["conclusion"],"groups":records,"scope":"All upstream kernel group jobs passed; original aggregate accepted; exact ZIP hashes and internal manifests verified."},indent=2)+"\n")
print("Verified",len(records),"group archives",key)
