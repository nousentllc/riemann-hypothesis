#!/usr/bin/env python3
"""Durable binary custody by release ID. No execution of retrieved artifacts.
The original archive digest and every uploaded byte are checked, including chunked assets.
A failed source workflow is never represented as an accepted proof."""
import hashlib,json,os,pathlib,subprocess,sys,urllib.parse
repo=os.environ["GITHUB_REPOSITORY"]
assert repo=="nousentllc/riemann-hypothesis"
token=os.environ["GH_TOKEN"]
def gh(*a):
    return subprocess.check_output(["gh",*a],text=True)
def digest(p):
    h=hashlib.sha256()
    with open(p,"rb") as f:
        for block in iter(lambda:f.read(1024*1024),b""):h.update(block)
    return h.hexdigest()
def curl(url,dest=None,accept="application/vnd.github+json",upload=None):
    cmd=["curl","--retry","3","-fsSL","-H","Authorization: Bearer "+token,"-H","Accept: "+accept]
    if upload is not None:cmd+=["-X","POST","-H","Content-Type: application/octet-stream","--data-binary","@"+str(upload)]
    if dest is not None:cmd+=["-o",str(dest)]
    cmd+=[url]
    if dest is not None:subprocess.run(cmd,check=True)
    else:return json.loads(subprocess.check_output(cmd))
def paginated(path,key=None):
    pages=json.loads(gh("api","--paginate","--slurp",path+("?per_page=100" if "?" not in path else "&per_page=100")))
    return [a for page in pages for a in (page[key] if key else page)]
def split_verified(path):
    # Keep any individual release asset comfortably below GitHub's 2 GiB limit.
    if path.stat().st_size<=1024**3:return [path]
    parts=[]
    with path.open("rb") as src:
        i=0
        while True:
            block=src.read(8*1024**2)
            if not block:break
            part=path.with_name(path.name+f".part{i:04d}");i+=1
            with part.open("wb") as dst:
                dst.write(block)
                for _ in range(63):
                    block=src.read(8*1024**2)
                    if not block:break
                    dst.write(block)
            parts.append(part)
    h=hashlib.sha256()
    for part in parts:
        with part.open("rb") as f:
            for block in iter(lambda:f.read(1024*1024),b""):h.update(block)
    assert h.hexdigest()==digest(path)
    path.unlink()
    return parts
cfg=json.loads(pathlib.Path(sys.argv[1]).read_text())
out=pathlib.Path(sys.argv[2]);out.mkdir(parents=True,exist_ok=True)
selected=sys.argv[3] if len(sys.argv)>3 else "all"
existing_id=int(sys.argv[4]) if len(sys.argv)>4 else 0
if selected!="all":
    cfg=[c for c in cfg if str(c["run"])==selected]
    assert len(cfg)==1,"run not in frozen allowlist"
records=[];source_runs=[];asset_paths=[]
for c in cfg:
    run=int(c["run"]);m=json.loads(gh("api",f"repos/{repo}/actions/runs/{run}"))
    assert m["head_sha"]==c["head"] and m["status"]=="completed"
    assert m["head_branch"]=="experiments/fm06-w07-formal-closure"
    arts=paginated(f"repos/{repo}/actions/runs/{run}/artifacts","artifacts")
    complete=len(arts)==c["count"]
    if selected=="all" or m["conclusion"]=="success":
        assert m["conclusion"]=="success" and complete,(run,len(arts),c["count"],m["conclusion"])
    source_runs.append({"run":run,"head":c["head"],"conclusion":m["conclusion"],"expected_count":c["count"],"available_count":len(arts),"complete":complete})
    for a in arts:
        assert not a["expired"] and a["digest"].startswith("sha256:")
        name=f'{run}-{a["id"]}-{a["name"]}.zip'
        assert pathlib.Path(name).name==name
        path=out/name
        curl(a["archive_download_url"],path)
        d=digest(path);size=path.stat().st_size
        assert d==a["digest"][7:] and size==a["size_in_bytes"],name
        parts=split_verified(path)
        record={"run":run,"head":c["head"],"artifact_id":a["id"],"original_name":name,"bytes":size,"sha256":d,"assets":[{"name":part.name,"bytes":part.stat().st_size,"sha256":digest(part)} for part in parts]}
        records.append(record);asset_paths.extend(parts)
manifest=out/"CUSTODY-MANIFEST.json"
manifest.write_text(json.dumps({"schema":"fm06-w14h-custody-v2","source_runs":source_runs,"records":records,"note":"Join listed pieces in manifest order, then verify original ZIP SHA-256. Custody is not a proof verdict."},indent=2)+"\n")
tag=f'fm06-w14h-custody-{os.environ["GITHUB_RUN_ID"]}-{os.environ["GITHUB_RUN_ATTEMPT"]}'
if existing_id:
    release=json.loads(gh("api",f"repos/{repo}/releases/{existing_id}"))
    assert release["draft"] and release["tag_name"]=="fm06-w14h-custody-48476546256-1"
else:
    release=json.loads(gh("api","--method","POST",f"repos/{repo}/releases","-f",f"tag_name={tag}","-f",f"target_commitish={cfg[0]['head']}","-f","name=FM-06 W14H binary custody (draft)","-f","body=Unpublished verification artifacts. No manuscript publication or new theorem claim.","-F","draft=true"))
assert release["draft"]
rid=release["id"]
upload_url=release["upload_url"].split("{",1)[0]
wanted={path.name:path for path in [*asset_paths,manifest]}
existing={a["name"]:a for a in paginated(f"repos/{repo}/releases/{rid}/assets")}
assert set(existing)<=set(wanted),"unexpected asset in existing draft"
for name,path in wanted.items():
    if name in existing:
        # Resume only verified matching assets; never clobber.
        a=existing[name]
        assert a["size"]==path.stat().st_size
        assert not a.get("digest") or a["digest"]=="sha256:"+digest(path)
    else:
        a=curl(upload_url+"?"+urllib.parse.urlencode({"name":name}),upload=path)
        assert a["name"]==name and a["size"]==path.stat().st_size
        if a.get("digest"):assert a["digest"]=="sha256:"+digest(path)
assets=paginated(f"repos/{repo}/releases/{rid}/assets")
assert len(assets)==len(wanted) and set(a["name"] for a in assets)==set(wanted)
readbacks=[]
for a in assets:
    path=wanted[a["name"]];expected=digest(path)
    assert a["size"]==path.stat().st_size
    tmp=out/"readback.tmp"
    curl(a["url"],tmp,"application/octet-stream")
    assert digest(tmp)==expected and tmp.stat().st_size==path.stat().st_size
    tmp.unlink()
    readbacks.append({"asset_id":a["id"],"name":a["name"],"bytes":a["size"],"sha256":expected})
assert json.loads(gh("api",f"repos/{repo}/releases/{rid}"))["draft"]
verdict={"status":"PASS" if all(s["complete"] for s in source_runs) else "PARTIAL","release_id":rid,"draft":True,"tag":release["tag_name"],"url":release["html_url"],"source_runs":source_runs,"artifacts":len(records),"artifact_bytes":sum(r["bytes"] for r in records),"manifest_sha256":digest(manifest),"readbacks":readbacks}
(out/"CUSTODY-VERDICT.json").write_text(json.dumps(verdict,indent=2)+"\n")
print(json.dumps({k:v for k,v in verdict.items() if k!="readbacks"},indent=2))
