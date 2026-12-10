#!/usr/bin/env python3
"""Archive exact GitHub Actions artifact ZIPs into a NEW draft release, then read back and hash the asset.
No publication, deletion, overwrite, private-data transfer, or claim of replay from archive alone."""
import hashlib, json, os, pathlib, subprocess, sys
repo=os.environ["GITHUB_REPOSITORY"]
assert repo=="nousentllc/riemann-hypothesis"
def gh(*a): return subprocess.check_output(["gh",*a],text=True)
def sha(p):
    h=hashlib.sha256()
    with open(p,"rb") as f:
        for block in iter(lambda:f.read(1024*1024),b""):h.update(block)
    return h.hexdigest()
def dl(url,p,accept="application/vnd.github+json"):
    subprocess.run(["curl","--retry","3","-fsSL","-H","Authorization: Bearer "+os.environ["GH_TOKEN"],"-H","Accept: "+accept,url,"-o",str(p)],check=True)
def runmeta(run):
    return json.loads(gh("api",f"repos/{repo}/actions/runs/{run}"))
def artifacts(run):
    return [a for page in json.loads(gh("api","--paginate","--slurp",f"repos/{repo}/actions/runs/{run}/artifacts?per_page=100")) for a in page["artifacts"]]
cfg=json.loads(pathlib.Path(sys.argv[1]).read_text())
out=pathlib.Path(sys.argv[2]);out.mkdir(parents=True,exist_ok=True)
records=[]
for c in cfg:
    run=int(c["run"]); meta=runmeta(run)
    assert meta["head_sha"]==c["head"] and meta["status"]=="completed"
    if c.get("require_success",True):assert meta["conclusion"]=="success"
    arts=artifacts(run);assert len(arts)==c["count"],(run,len(arts),c["count"])
    for a in arts:
        assert not a["expired"] and a["digest"].startswith("sha256:")
        name=f'{run}-{a["id"]}-{a["name"]}.zip'
        path=out/name
        dl(a["archive_download_url"],path)
        digest=sha(path);assert digest==a["digest"][7:] and path.stat().st_size==a["size_in_bytes"],name
        records.append({"run":run,"head":c["head"],"artifact_id":a["id"],"name":name,"bytes":path.stat().st_size,"sha256":digest})
manifest=out/"CUSTODY-MANIFEST.json"
manifest.write_text(json.dumps({"scope":"Original Actions artifact ZIPs; content and provider digest matched. Earlier 166-root artifact is logs/receipt, not raw export.","records":records},indent=2)+"\n")
tag=f'fm06-w14h-custody-{os.environ["GITHUB_RUN_ID"]}-{os.environ["GITHUB_RUN_ATTEMPT"]}'
# Draft asset storage is intentionally separate from publication.
gh("release","create",tag,"--repo",repo,"--draft","--target",os.environ["GITHUB_SHA"],"--title","FM-06 W14H binary custody (draft)","--notes","Unpublished verification artifacts; no manuscript publication or new theorem claim.")
rel=json.loads(gh("api",f"repos/{repo}/releases/tags/{tag}"));assert rel["draft"]
# Archive each original ZIP individually, retaining exact bytes; no recompression and no overwrite.
readbacks=[]
for path in [*(out/r["name"] for r in records),manifest]:
    gh("release","upload",tag,str(path),"--repo",repo)
assets=[a for pg in json.loads(gh("api","--paginate","--slurp",f"repos/{repo}/releases/{rel['id']}/assets?per_page=100")) for a in pg]
assert len(assets)==len(records)+1
for asset in assets:
    path=out/asset["name"]
    assert path.is_file() and asset["size"]==path.stat().st_size
    expected=sha(path)
    if asset.get("digest"):assert asset["digest"]=="sha256:"+expected
    tmp=out/"readback.tmp"
    dl(asset["url"],tmp,"application/octet-stream")
    assert sha(tmp)==expected and tmp.stat().st_size==path.stat().st_size
    tmp.unlink()
    readbacks.append({"asset_id":asset["id"],"name":asset["name"],"bytes":asset["size"],"sha256":expected})
verdict={"status":"PASS","release_id":rel["id"],"draft":True,"tag":tag,"url":rel["html_url"],"artifacts":len(records),"artifact_bytes":sum(r["bytes"] for r in records),"manifest_sha256":sha(manifest),"readbacks":readbacks}
(out/"CUSTODY-VERDICT.json").write_text(json.dumps(verdict,indent=2)+"\n")
print(json.dumps({k:v for k,v in verdict.items() if k!="readbacks"},indent=2))
