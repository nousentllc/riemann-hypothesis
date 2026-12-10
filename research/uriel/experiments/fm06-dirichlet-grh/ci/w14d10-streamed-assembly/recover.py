#!/usr/bin/env python3
"""Verify production archives and recover exact original compiled modules into
a byte-preserving, optionally compressed filesystem. Never invent proof roots."""
import csv,hashlib,json,os,pathlib,re,shutil,subprocess,sys,zipfile
out,imports,common=map(pathlib.Path,sys.argv[1:4]); limit=int(sys.argv[4])
assert limit in (20,100)
repo=os.environ["GITHUB_REPOSITORY"]; assert repo=="nousentllc/riemann-hypothesis"
run=48485480115; pin="9df5699ca30b30774eaa2a22379af533887532ec"
token=os.environ["GH_TOKEN"]
out.mkdir(exist_ok=True,parents=True);imports.mkdir(exist_ok=True,parents=True)
def gh(*args): return json.loads(subprocess.check_output(["gh",*args],text=True))
def pages(ep,key): return [x for page in gh("api","--paginate","--slurp",ep+"?per_page=100") for x in page[key]]
m=gh("api",f"repos/{repo}/actions/runs/{run}")
assert m["head_sha"]==pin and m["head_branch"]=="experiments/fm06-w07-formal-closure"
if limit==100: assert m["status"]=="completed" and m["conclusion"]=="success"
jobs=pages(f"repos/{repo}/actions/runs/{run}/jobs","jobs")
for i in range(limit):
    match=[j for j in jobs if j["name"]==f"kernel ({i})"]
    assert len(match)==1 and match[0]["conclusion"]=="success",(i,match)
arts=pages(f"repos/{repo}/actions/runs/{run}/artifacts","artifacts")
assert len({a["name"] for a in arts})==len(arts)
def sha(p):
    with p.open("rb") as f:return hashlib.file_digest(f,"sha256").hexdigest()
def digest(b):return hashlib.sha256(b).hexdigest()
axioms={"Classical.choice","Quot.sound","propext"}
names=("OddScaleCommon.lean","OddExecution.lean","OddBudget.lean","FastRouting.lean","FastArithmetic.lean","ScalableArithmetic.lean","RawBridge.lean","RawArithmetic.lean","Interpretation.lean","CoordinateRank.lean","CertificateBridge.lean","ConductorReduction.lean")
partition=(common/"partition.csv").read_bytes()
assert digest(partition)=="6188b28ce6c8e3c8283bbcb8391495987b93c129e494e8d579f381fc4f40b4d8"
rows=list(csv.DictReader(partition.decode().splitlines()));assert len(rows)==1000
records=[];root_names=set(); modules=set(); total_bytes=0
for i in range(limit):
    matches=[a for a in arts if a["name"]==f"fm06-w14-odd-packed-10m-batch-{i}-{run}-1"]
    assert len(matches)==1,(i,matches);a=matches[0]
    assert not a["expired"] and a["digest"].startswith("sha256:")
    path=out/"batch-download.zip"
    subprocess.run(["curl","--retry","4","-fsSL","-H","Authorization: Bearer "+token,a["archive_download_url"],"-o",str(path)],check=True)
    assert path.stat().st_size==a["size_in_bytes"] and sha(path)==a["digest"][7:]
    with zipfile.ZipFile(path) as z:
        entries={f.filename:f for f in z.infolist() if not f.is_dir()}
        assert len(entries)==sum(not f.is_dir() for f in z.infolist())
        for f in z.infolist():
            q=pathlib.PurePosixPath(f.filename)
            assert not q.is_absolute() and ".." not in q.parts and not ((f.external_attr>>16 & 0o170000)==0o120000)
        def read(n):return z.read(n)
        def js(n):return json.loads(read(n))
        manifest_dirs=["common","batch"]+[f"groups/g{k:04d}" for k in range(i*10,i*10+10)]
        verified=set(); hashes={}; bytes_i=0
        for dr in manifest_dirs:
            mpath=dr+"/SHA256SUMS";verified.add(mpath)
            for ln in read(mpath).decode().splitlines():
                match=re.fullmatch(r"([0-9a-f]{64})  ([^/]+)",ln);assert match,ln
                expected,name=match.groups();n=dr+"/"+name
                assert n in entries and n not in verified
                h=hashlib.sha256()
                if name.endswith(".olean"):
                    assert name not in modules and dr!="common"
                    modules.add(name); dst=imports/name
                    assert not dst.exists()
                    with z.open(n) as src,dst.open("wb") as f:
                        for b in iter(lambda:src.read(4*1024*1024),b""):
                            f.write(b);h.update(b)
                    assert dst.stat().st_size==entries[n].file_size
                    bytes_i+=dst.stat().st_size
                else:
                    with z.open(n) as src:
                        for b in iter(lambda:src.read(4*1024*1024),b""):h.update(b)
                assert h.hexdigest()==expected,(i,n)
                verified.add(n);hashes[n]=expected
        # Only the redundant common source checksum inventory is not included
        # in the manifest. Read it to check ZIP CRC; all source bytes were checked above.
        assert set(entries)-verified<={"common/source.sha256"},set(entries)-verified
        for n in set(entries)-verified:read(n)
        assert read("common/partition.csv")==partition
        assert js("common/packed-verdict.json")["status"]=="PASS"
        for n in names:assert read("common/"+n)==(common/n).read_bytes(),n
        bplan=js("batch/batch-plan.json");bv=js("batch/verdict.json")
        tag=f"B10000000Y167Batch{i:03d}";module="OddScale"+tag
        root=f"FM06.OddScale.{tag}.excluded"
        lo=3+(10000000-2)*i*10//1000; hi=2+(10000000-2)*(i+1)*10//1000
        assert bv["status"]=="PASS" and all(bv[k]==v for k,v in bplan.items())
        assert (bplan["batch"],bplan["B"],bplan["y"],bplan["lo"],bplan["hi"],bplan["module"],bplan["root"])==(i,10000000,167,lo,hi,module,root)
        assert set(bv["roots"])=={root} and set(bv["roots"][root])<=axioms
        assert bv["source_sha256"]==hashes["batch/"+module+".lean"] and bv["olean_sha256"]==hashes["batch/"+module+".olean"]
        assert len(bplan["records"])==10
        part_count=0
        for k,record in zip(range(i*10,i*10+10),bplan["records"]):
            dr=f"groups/g{k:04d}";p=js(dr+"/plan.json");v=js(dr+"/verdict.json")
            assert v["status"]=="PASS" and p==v["plan"]
            assert (p["B"],p["y"],p["k"],p["groups"],p["width"])==(10000000,167,k,1000,64)
            assert record["plan"]=={key:value for key,value in p.items() if key not in ("roots","shards")}
            assert record["root_count"]==len(v["roots"]) and record["shard_count"]==len(p["shards"])
            assert record["source_sha256"]==v["source_sha256"] and record["olean_sha256"]==v["olean_sha256"]
            assert set(v["roots"])=={t["name"] for t in p["roots"]} and not root_names.intersection(v["roots"])
            assert all(set(ax)<=axioms for ax in v["roots"].values());root_names.update(v["roots"])
            part_count+=len(v["roots"])
            for n in names: assert read(dr+"/"+n)==(common/n).read_bytes()
            row={key:int(value) for key,value in rows[k].items()}
            for n in ("lo","hi","pairs","bases","labels"):assert p[n]==row[n]
            assert p["conductors"]==row["slots"] and p["distinctAdmissible"]==row["conductors"] and p["minLower"]==row["minlower"] and row["failed"]==0
            for kind in ("data","proof"):
                n=p[kind+"Module"]
                assert v["source_sha256"][kind]==hashes[dr+"/"+n+".lean"]
                assert v["olean_sha256"][kind]==hashes[dr+"/"+n+".olean"]
        assert part_count==bplan["part_root_count"]
        root_names.add(root);total_bytes+=bytes_i
        records.append({"batch":i,"lo":lo,"hi":hi,"module":module,"root":root,"part_root_count":part_count,"source_sha256":bv["source_sha256"],"olean_sha256":bv["olean_sha256"],"artifact_id":a["id"],"artifact_sha256":a["digest"][7:],"zip_bytes":a["size_in_bytes"],"import_bytes":bytes_i,"scope":"all original compiled module bytes and manifest entries verified"})
    path.unlink()
    print("Accepted artifact",i,"raw import bytes",bytes_i,"cumulative",total_bytes,flush=True)
assert len(modules)==21*limit and len(records)==limit
assert records[0]["lo"]==3 and all(x["hi"]+1==y["lo"] for x,y in zip(records,records[1:]))
(out/"recovery-receipt.json").write_text(json.dumps({"status":"PASS","run":run,"pin":pin,"batches":records,"import_bytes":total_bytes,"module_count":len(modules),"group_and_batch_root_count":len(root_names),"scope":"Recovery of previously kernel-checked bytes only; final aggregate gate separate."},indent=2)+"\n")
