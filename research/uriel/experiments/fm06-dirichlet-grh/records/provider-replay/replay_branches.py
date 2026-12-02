"""Replay genuine stored-proof dependencies and measure the stock provider import."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile
import time
from probe_imports import environment, link_module
from provider_restore import closure, HEADERS, load, manifest, REV, sha, SOURCE, write

CHILD="CompanionTheory.SpectralGeometry.LocalGlobalProofs.AdelicAnalysis.Imports"
STANDARD={"Classical.choice","Quot.sound","propext"}
def inspect_roots(path,receipt,expected_axioms):
    expected=set(receipt["command"][3:]);names={0:""};roots={};axioms=set();digest=hashlib.sha256()
    with path.open("rb") as stream:
        for line in stream:
            digest.update(line)
            if line.startswith(b'{"in":'):
                item=json.loads(line)
                component=item.get("str") or item["num"]
                parent=names[component["pre"]]
                part=component.get("str",str(component.get("i")))
                names[item["in"]]=parent+"."+part if parent else part
            elif line.startswith((b'{"thm":',b'{"def":',b'{"opaque":',b'{"axiom":')):
                kind,obj=next(iter(json.loads(line).items()))
                name=names[obj["name"]]
                if kind=="axiom":
                    assert not obj["isUnsafe"]
                    axioms.add(name)
                if name in expected:
                    assert kind!="axiom" and isinstance(obj["value"],int) and name not in roots
                    roots[name]=dict(kind=kind,type_id=obj["type"],value_id=obj["value"])
    assert set(roots)==expected, sorted(expected-set(roots))
    assert axioms==expected_axioms,sorted(axioms)
    assert digest.hexdigest()==receipt["stream_sha256"] and path.stat().st_size==receipt["stream_bytes"]
    return dict(bytes=path.stat().st_size,sha256=digest.hexdigest(),axiom_declarations=sorted(axioms),roots=roots)
def measured(label,cmd,cwd,env,evidence,stream=None,check=True):
    proc_log=evidence/(label+".time")
    stdout=stream if stream else evidence/(label+".log")
    start=time.monotonic()
    with stdout.open("wb") as f, (evidence/(label+".stderr")).open("wb") as err:
        with subprocess.Popen(cmd,cwd=cwd,env=env,stdout=f,stderr=err) as run:
            _,status,usage=os.wait4(run.pid,0)
            run.returncode=os.waitstatus_to_exitcode(status)
    timing=dict(wall_seconds=round(time.monotonic()-start,3),child_user_seconds=usage.ru_utime,
                child_system_seconds=usage.ru_stime,peak_rss_bytes=usage.ru_maxrss*(1 if sys.platform=="darwin" else 1024))
    write(proc_log,timing)
    record=dict(command=[Path(cmd[0]).name,*map(str,cmd[1:])],exit=run.returncode,**timing,
        stderr_sha256=sha(evidence/(label+".stderr")),time_sha256=sha(proc_log))
    if stream: record.update(stream_sha256=sha(stream),stream_bytes=stream.stat().st_size)
    else:record.update(log_sha256=sha(stdout))
    write(evidence/(label+".json"),record)
    if check and run.returncode:raise ValueError(f"{label} failed ({run.returncode}): "+(evidence/(label+".stderr")).read_text()[:450]+(stdout.read_text()[:450] if not stream else ""))
    return record
def run(a):
    root=a.work.resolve(); previous=a.previous.resolve();bins=a.bin.resolve()
    hdir=previous/"w02-graph/import-headers.jsonl"; assert sha(hdir)==HEADERS
    graph=dict(map(json.loads,hdir.open()));rows=manifest(previous/"w02-inputs")
    build=root/"runs"/a.family
    evidence=build/"evidence";evidence.mkdir(parents=True,exist_ok=True)
    if (evidence/"result.json").exists():raise FileExistsError("Choose an unused run directory")
    fresh={}
    if a.family=="fresh-two":
        rebuilt=load(root/"source-build-two.json")
        audit=load(root/"owner-audit-500.json")
        assert rebuilt["provider"]==REV and rebuilt["owner_audit_sha256"]==sha(root/"owner-audit-500.json")
        cases=[r for r in load(root/"branches-500.json") if r["name"] in rebuilt["results"]]
        assert len(cases)==len(rebuilt["results"])==2
        for r in cases:
            value=rebuilt["results"][r["name"]]
            assert value["compiler"]["exit"]==0 and value["module"]==r["owner"]
            assert audit["owners"][r["owner"]]["source"]==value["source"]
            fresh[r["owner"]]=value["rebuilt_parts"]
    else:
        cases=load(root/("branches-"+a.family+".json")) if a.family!="child" else []
    owners=sorted({r["owner"] for r in cases}) if cases else [CHILD]
    names=[r["name"] for r in cases]
    modules=set().union(*(closure(graph,n) for n in owners));lib=build/"lib";lib.mkdir(exist_ok=True)
    for m in sorted(modules):
        filename=rows[m][1]
        receipt=load(root/"measurements"/(filename+".json"))
        assert receipt["module"]==m and receipt["archive_sha256"]==rows[m][2]
        if m in fresh:
            base=(root/"source-build-two-exact/rebuilt").joinpath(*m.split("."))
            assert set(fresh[m])=={".olean",".olean.private",".olean.server"}
            for s,h in fresh[m].items():
                src=Path(str(base)+s);assert sha(src)==h
                dest=Path(str(lib.joinpath(*m.split(".")))+s);dest.parent.mkdir(parents=True,exist_ok=True)
                if not dest.exists():os.link(src,dest)
                assert sha(dest)==h
        else:link_module(root,lib,m,filename)
    env=environment(a,lib)
    env["LEAN_PATH"]=str(build)+os.pathsep+env["LEAN_PATH"]
    targets="".join("#check "+n+"\n#print axioms "+n+"\n" for n in names)
    harness="".join("import "+m+"\n" for m in owners)+targets
    source=build/"BranchReadback.lean"
    if a.resume_readback:
        assert source.read_text()==harness
        job=load(evidence/"readback.json")
        assert job["exit"]==0 and job["log_sha256"]==sha(evidence/"readback.log")
        assert job["stderr_sha256"]==sha(evidence/"readback.stderr") and (build/"BranchReadback.olean").is_file()
    else:
        source.write_text(harness)
        job=measured("readback",[bins/"lean","-j1","-o","BranchReadback.olean","BranchReadback.lean"],build,env,evidence)
    facts=dict(provider=REV,source_closure_modules=len(modules),owner_modules=owners,targets=names,
        harness_sha256=sha(build/"BranchReadback.lean"),harness_olean_sha256=sha(build/"BranchReadback.olean"),readback=job,
        module_list_sha256=hashlib.sha256("".join(m+"\n" for m in sorted(modules)).encode()).hexdigest())
    if fresh:facts["source_built_owner_parts"]=fresh
    if not names:write(evidence/"result.json",facts);return
    output=(evidence/"readback.log").read_text()
    readbacks=dict(re.findall(r"^'(.+?)' depends on axioms:\s*\[([^\]]+)\]",output,re.M))
    for n in names:
        assert n in readbacks or ("'"+n+"' does not depend on any axioms") in output,n
    axioms={x.strip() for v in readbacks.values() for x in v.split(",") if x.strip()}
    facts["target_axioms"]={n:sorted(x.strip() for x in readbacks.get(n,"").split(",") if x.strip()) for n in names}
    stream=build/"branches.ndjson"
    export_cmd=[bins/"leanexport","BranchReadback","--",*names]
    if a.resume_readback and (evidence/"export.json").is_file():
        exp=load(evidence/"export.json")
        assert exp["exit"]==0 and exp["command"]==["leanexport","BranchReadback","--",*names]
        assert exp["stream_bytes"]==stream.stat().st_size and exp["stream_sha256"]==sha(stream)
    else:
        exp=measured("export",export_cmd,build,env,evidence,stream)
    audited=inspect_roots(stream,exp,axioms)
    write(evidence/"stream-audit.json",audited)
    for tool,cmd in [("leanchecker",[bins/"leanchecker","--from-export",stream.name]),
                     ("conron",[bins/"con-ron","--verified","--jobs=2",stream.name])]:
        existing=evidence/(tool+".json")
        if a.resume_readback and existing.is_file():
            rec=load(existing)
            assert rec["stream_sha256"]==exp["stream_sha256"] and rec["command"]==[Path(cmd[0]).name,*cmd[1:]]
            assert rec["log_sha256"]==sha(evidence/(tool+".log")) and rec["stderr_sha256"]==sha(evidence/(tool+".stderr"))
        else:
            rec=measured(tool,cmd,build,env,evidence,check=False)
            rec["stream_sha256"]=exp["stream_sha256"]
            write(existing,rec)
        facts[tool]=rec
    lean_ok=facts["leanchecker"]["exit"]==0 and "Lean default kernel accepts the solution" in (evidence/"leanchecker.log").read_text()
    found=re.search(r"con-ron: accepted (\d+) declarations \(--verified\)",(evidence/"conron.log").read_text())
    con_ok=facts["conron"]["exit"]==0 and bool(found)
    facts.update(stream=audited,verified_declarations=int(found[1]) if con_ok else None,only_standard_axioms=axioms<=STANDARD,
        terminal_acceptance={"leanchecker":lean_ok,"conron":con_ok})
    write(evidence/"result.json",facts)
    if not (lean_ok and con_ok):raise SystemExit("See separate terminal checker logs")
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for name in ("work","previous","bin","lls","records"):p.add_argument("--"+name,type=Path,required=True)
    p.add_argument("--family",required=True)
    p.add_argument("--resume-readback",action="store_true")
    run(p.parse_args())
