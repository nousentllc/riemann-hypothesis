"""Inspect exact pinned provider archives and run stock Lean on the original wrapper."""
import argparse
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tarfile
import tempfile
import time

REV = "507a75d91d131d627b380df4e32f6e9fb21dd067"
MANIFEST = "af49e586c8a073ca0de4669cc68e32604a014b00bf574c931b0a47c2d0fe81f9"
SOURCE = "36ba61e242825967291e1bba5fbe06df722218087b86dc437a6e51c5aff2ca80"
HEADERS = "1b58343eca26e19ced82e06751021d7a25e603808cf88b29a88352a91009b820"
LEANTAR = "97ddd119805f7d020bb823f818140b078eb37057b1b53174899c0d9aff0ea6c7"
FIRST = "Development.AutomorphicArithmetic.ThetaCorrespondence.ThetaPairLifts.ThirdPlaceSeries.EveryCharacterOfLiteratureOfVWin"
BASE = "https://rh-cache.taucetiproject.org/artifacts/leanprover-community/riemann-hypothesis/"
SEED = "FM06-W02-provider-storage-v1/" + REV
PARTS = (".olean", ".olean.server", ".olean.private")
RUNTIME = (".ir", ".ir.sig")
def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()
def write(path, data):
    tmp=path.with_suffix(path.suffix+".part")
    tmp.write_text(json.dumps(data,indent=2,ensure_ascii=False)+"\n")
    tmp.replace(path)
def load(path):
    return json.loads(path.read_text())
def rank(name):
    return hashlib.sha256((SEED+"/"+name).encode()).digest()
def closure(graph, root):
    todo=[root]; seen=set()
    while todo:
        current=todo.pop()
        if current in seen or current not in graph:
            continue
        seen.add(current)
        todo.extend(graph[current])
    return seen
def manifest(inputs):
    path=inputs/"ci-modules.jsonl.gz"
    assert sha(path)==MANIFEST
    with gzip.open(path,"rt") as f:
        next(f)
        rows={r[0]:r[1:] for r in map(json.loads,f)}
    assert len(rows)==149395
    return rows
def plan(args):
    archive=args.inputs/"provider-source.tar.gz"
    assert sha(archive)==SOURCE and sha(args.headers)==HEADERS
    graph=dict(map(json.loads,args.headers.open()))
    population=closure(graph,"Main")
    assert population==set(manifest(args.inputs)) and len(population)==149395
    groups=defaultdict(list); sizes={}
    with tarfile.open(archive,"r|gz") as f:
        for item in f:
            parts=Path(item.name).parts
            if len(parts)<3 or parts[1]!="src" or not item.isfile() or not item.name.endswith(".lean"):
                continue
            name=".".join(parts[2:])[:-5]
            if name in population:
                sizes[name]=item.size
                groups[item.size.bit_length()-1].append(name)
    assert set(sizes)==population and sum(sizes.values())==872021066
    sample=[]
    for key,group in sorted(groups.items()):
        chosen=sorted(group,key=rank)[:args.per_stratum]
        sample.append(dict(log2_source_bytes=key,population=len(group),draw=len(chosen),modules=chosen))
    assert FIRST in population
    write(args.work/"plan.json",dict(provider=REV,manifest_sha256=MANIFEST,source_sha256=SOURCE,
        headers_sha256=HEADERS,seed=SEED,per_stratum=args.per_stratum,strata=sample,
        population=len(population),first=FIRST,first_source_bytes=sizes[FIRST],
        first_project_imports=len(set(graph[FIRST])&population),first_source_closure=len(closure(graph,FIRST)),
        sample_total=sum(row["draw"] for row in sample)))
def fetch(module,row,inputs,work,bin_dir,allow_network):
    key,filename,digest=row
    import re
    assert re.fullmatch(r"[0-9a-f]{16}\.ltar",filename) and re.fullmatch(r"[0-9a-f]{64}",digest)
    names=module.split(".")
    if any(not n or "/" in n or "\\" in n for n in names):
        raise ValueError(module)
    cache=work/"archives"; cache.mkdir(exist_ok=True)
    artifact=next((p for p in [inputs/filename,work/filename,cache/filename] if p.is_file()),cache/filename)
    if not artifact.exists():
        if not allow_network:
            raise FileNotFoundError(filename)
        url=BASE+filename[:-5]+".art"
        tmp=cache/(filename+f".{os.getpid()}.part")
        subprocess.run(["curl","--fail","--silent","--show-error","--location",
                        "--proto","=https","--proto-redir","=https","--retry","3","--retry-all-errors",
                        "--max-time","90","--output",str(tmp),url],check=True)
        if sha(tmp)!=digest:
            raise ValueError("archive checksum mismatch "+filename)
        tmp.replace(artifact)
    assert sha(artifact)==digest,filename
    # A directory per archive prevents file-name collisions between modules.
    dest=work/"objects"/filename[:-5]
    dest.parent.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory(dir=dest.parent,prefix=".extract-") as tmpdir:
        payload=Path(tmpdir)/"payload"
        for d in ("lib","ir"):(payload/d).mkdir(parents=True)
        job=[dict(file=str(artifact.resolve()),hash=key,base=[str((payload/d).resolve()) for d in ("lib","ir")])]
        proc=subprocess.run([bin_dir/"leantar","--jobs","1","-f","-x","-j","-"],input=json.dumps(job),
                            text=True,capture_output=True)
        if proc.returncode:
            raise RuntimeError(f"leantar exited {proc.returncode} for {module} ({filename}): "+(proc.stderr+proc.stdout)[:1000])
        if not dest.exists():
            try:payload.rename(dest)
            except OSError:
                if not dest.is_dir():raise
        if payload.exists():
            existing={p.relative_to(dest) for p in dest.rglob("*") if p.is_file()}
            extracted={p.relative_to(payload) for p in payload.rglob("*") if p.is_file()}
            if not existing<=extracted:raise ValueError("Unexpected prior object files: "+module)
            for relative in sorted(extracted):
                original,target=payload/relative,dest/relative
                target.parent.mkdir(parents=True,exist_ok=True)
                if not target.exists():
                    try:os.link(original,target)
                    except FileExistsError:pass
                if sha(target)!=sha(original):raise ValueError("Prior object differs: "+str(target))
    lib=dest/"lib"
    parts={}
    for suff in PARTS+RUNTIME:
        file=lib/(names[-1]+suff)
        if file.is_file():
            parts[suff]=dict(bytes=file.stat().st_size,allocation=file.stat().st_blocks*512,sha256=sha(file))
    assert ".olean" in parts,module
    files=[f for f in dest.rglob("*") if f.is_file()]
    return dict(module=module,filename=filename,archive_sha256=digest,archive_bytes=artifact.stat().st_size,
        parts=parts,all_restored_bytes=sum(f.stat().st_size for f in files),
        lean_object_bytes=sum(v["bytes"] for k,v in parts.items() if k in PARTS))
def restore(args):
    rows=manifest(args.inputs)
    assert sha(args.bin/"leantar")==LEANTAR
    spec=load(args.work/"plan.json")
    if args.list:
        names=load(args.list)
    else:
        names=[m for s in spec["strata"] for m in s["modules"]]+[FIRST]
    names=list(dict.fromkeys(names));assert all(n in rows for n in names)
    directory=args.work/"measurements";directory.mkdir(exist_ok=True)
    def one(n):
        key,filename,digest=rows[n]
        rc=directory/(filename+".json")
        if rc.is_file():
            prior=load(rc)
            archive=next((p for p in (args.inputs/filename,args.work/filename,args.work/"archives"/filename) if p.is_file()),None)
            if archive and sha(archive)==digest and prior["archive_sha256"]==digest and prior["module"]==n:
                lib=args.work/"objects"/filename[:-5]/"lib"
                for suffix,part in prior["parts"].items():
                    if sha(lib/(n.rsplit(".",1)[-1]+suffix))!=part["sha256"]:raise ValueError("Prior object differs: "+n)
                return prior["archive_bytes"]
        value=fetch(n,rows[n],args.inputs,args.work,args.bin,args.fetch)
        write(directory/(value["filename"]+".json"),value)
        return value["archive_bytes"]
    started=time.monotonic()
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        sizes=list(pool.map(one,names))
    print(f"Validated {len(names)} pinned archives, {sum(sizes)} compressed bytes, {time.monotonic()-started:.3f} seconds")
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode",choices=["plan","restore"])
    for key in ("inputs","work"):p.add_argument("--"+key,type=Path,required=True)
    p.add_argument("--bin",type=Path);p.add_argument("--headers",type=Path)
    p.add_argument("--per-stratum",type=int,default=32)
    p.add_argument("--jobs",type=int,default=6)
    p.add_argument("--list",type=Path);p.add_argument("--fetch",action="store_true")
    a=p.parse_args();a.work.mkdir(exist_ok=True,parents=True)
    if a.mode=="plan":plan(a)
    else:restore(a)
