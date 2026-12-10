#!/usr/bin/env python3
"""Append verified successful-run ZIPs to the existing unpublished custody release.
No new release creation, overwrite, deletion, publication, or trust in status as proof."""
import hashlib,json,os,pathlib,subprocess,sys,urllib.parse,zipfile
repo=os.environ["GITHUB_REPOSITORY"]; assert repo=="nousentllc/riemann-hypothesis"
token=os.environ["GH_TOKEN"]; shard=int(sys.argv[1]); assert 0<=shard<=5
out=pathlib.Path(sys.argv[2]); out.mkdir(parents=True,exist_ok=True)
def gh(*a):return json.loads(subprocess.check_output(["gh",*a],text=True))
def pages(path,key=None):
    xs=gh("api","--paginate","--slurp",path+("?per_page=100" if "?" not in path else "&per_page=100"))
    return [a for page in xs for a in (page[key] if key else page)]
def sha(p):
    with p.open("rb") as f:return hashlib.file_digest(f,"sha256").hexdigest()
def curl(url,dest=None,accept="application/vnd.github+json",upload=None):
    cmd=["curl","--retry","3","-fsSL","-H","Authorization: Bearer "+token,"-H","Accept: "+accept]
    if upload is not None:cmd+=["-X","POST","-H","Content-Type: application/octet-stream","--data-binary","@"+str(upload)]
    if dest is not None:subprocess.run(cmd+["-o",str(dest),url],check=True)
    else:return json.loads(subprocess.check_output(cmd+[url]))
rid=476198405
rel=gh("api",f"repos/{repo}/releases/{rid}")
assert rel["draft"] and rel["tag_name"]=="fm06-w14h-custody-48476546256-1"
upload_url=rel["upload_url"].split("{",1)[0]
existing={a["name"]:a for a in pages(f"repos/{repo}/releases/{rid}/assets")}
def archive(path,name,digest):
    assert path.stat().st_size<2*1024**3
    a=existing.get(name)
    if a is None:
        a=curl(upload_url+"?"+urllib.parse.urlencode({"name":name}),upload=path)
    assert a["name"]==name and a["size"]==path.stat().st_size
    if a.get("digest"):assert a["digest"]=="sha256:"+digest
    readback=out/"readback.tmp";curl(a["url"],readback,"application/octet-stream")
    assert readback.stat().st_size==path.stat().st_size and sha(readback)==digest
    readback.unlink()
    return a["id"]
cfg=json.loads(pathlib.Path(__file__).with_name("accepted-runs.json").read_text())
records=[]
for c in cfg:
    if (c.get("category")=="1m")!=(shard<5):continue
    run=c["run"]; m=gh("api",f"repos/{repo}/actions/runs/{run}")
    assert m["status"]=="completed" and m["conclusion"]=="success" and m["head_sha"]==c["head"] and m["head_branch"]=="experiments/fm06-w07-formal-closure"
    arts=sorted(pages(f"repos/{repo}/actions/runs/{run}/artifacts","artifacts"),key=lambda a:a["id"])
    assert len(arts)==c["count"]
    for i,a in enumerate(arts):
        if shard<5 and i%5!=shard:continue
        assert not a["expired"] and a["digest"].startswith("sha256:")
        name=f'{run}-{a["id"]}-{a["name"]}.zip'
        assert pathlib.Path(name).name==name
        path=out/name;curl(a["archive_download_url"],path)
        digest=sha(path);assert "sha256:"+digest==a["digest"] and path.stat().st_size==a["size_in_bytes"]
        with zipfile.ZipFile(path) as z:assert z.testzip() is None
        aid=archive(path,name,digest)
        records.append({"run":run,"source_head":c["head"],"artifact_id":a["id"],"release_asset_id":aid,"name":name,"bytes":path.stat().st_size,"sha256":digest,"zip_crc":"PASS","release_readback":"PASS"})
        path.unlink()
assert len(records)==(21 if shard==0 else 20 if shard<5 else 13),(shard,len(records))
manifest=out/f'W14H-append-{os.environ["GITHUB_RUN_ID"]}-{os.environ["GITHUB_RUN_ATTEMPT"]}-shard{shard}.json'
manifest.write_text(json.dumps({"status":"PASS","draft_release_id":rid,"shard":shard,"records":records,"scope":"Exact source ZIP bytes and readback; no new mathematical proof acceptance."},indent=2)+"\n")
h=sha(manifest);archive(manifest,manifest.name,h)
assert gh("api",f"repos/{repo}/releases/{rid}")["draft"]
print(json.dumps({"status":"PASS","release_id":rid,"shard":shard,"archives":len(records),"bytes":sum(r["bytes"] for r in records),"manifest_sha256":h},indent=2))
