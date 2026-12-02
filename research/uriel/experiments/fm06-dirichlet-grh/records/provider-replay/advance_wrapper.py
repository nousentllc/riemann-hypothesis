"""Advance the unchanged wrapper by complete source-import closures within a fixed per-step limit."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
import re
import signal
import shutil
import subprocess
import time
from pathlib import Path
from probe_imports import LEAN, LLS, WRAPPER, environment, link_module
from provider_restore import FIRST, HEADERS, LEANTAR, REV, closure, fetch, load, manifest, sha, write

def advance(a):
    work=a.work.resolve(); previous=a.previous.resolve(); bins=a.bin.resolve(); lls=a.lls.resolve()
    bootstrap=load(work/"probe/whole-child/result.json")
    assert bootstrap["lean_sha256"]==sha(bins/"lean")==LEAN
    assert sha(bins/"leantar")==LEANTAR and sha(lls/"Unconditional/LLSUnconditional.lean")==WRAPPER
    assert sha(lls/".lake/build/lib/lean/LLS.olean")==LLS
    headers=previous/"w02-graph/import-headers.jsonl"; assert sha(headers)==HEADERS
    graph=dict(map(json.loads,headers.open())); inputs=previous/"w02-inputs"; rows=manifest(inputs)
    build=work/"probe"/a.label;lib=build/"lib";lib.mkdir(parents=True,exist_ok=False)
    for ns in {m.split(".")[0] for m in rows if "." in m}:
        (lib/ns).mkdir(exist_ok=True)
    if a.from_result:
        earlier=load(a.from_result)
        assert earlier["provider"]==REV and earlier["wrapper_sha256"]==WRAPPER
        supplied=set(earlier["supplied_modules"])
        initial_missing=earlier["events"][-1]["missing"]
    else:
        supplied=set(bootstrap["supplied"])
        initial_missing=bootstrap["events"][-1]["missing"]
    starting_count=len(supplied)
    def install(module):
        key,filename,digest=rows[module]
        rc=work/"measurements"/(filename+".json")
        if rc.exists():
            rec=load(rc)
            assert rec["archive_sha256"]==digest and rec["module"]==module
            for suffix,item in rec["parts"].items():
                f=work/"objects"/filename[:-5]/"lib"/(module.split(".")[-1]+suffix)
                assert sha(f)==item["sha256"]
        else:
            rec=fetch(module,rows[module],inputs,work,bins,a.fetch)
            write(rc,rec)
        link_module(work,lib,module,filename)
    def install_set(names):
        with ThreadPoolExecutor(max_workers=a.jobs) as pool:list(pool.map(install,sorted(names)))
    if a.base_library:
        base=a.base_library.resolve()
        present={".".join(p.relative_to(base).with_suffix("").parts) for p in base.rglob("*.olean")}
        if present!=supplied:raise ValueError("Base library differs from the previous supplied module set")
        def check_base(module):
            record=load(work/"measurements"/(rows[module][1]+".json"))
            if record["archive_sha256"]!=rows[module][2]:raise ValueError("Base archive differs")
            path=base.joinpath(*module.split("."))
            for suffix,part in record["parts"].items():
                if sha(Path(str(path)+suffix))!=part["sha256"]:raise ValueError("Base object differs: "+module)
        with ThreadPoolExecutor(max_workers=a.jobs) as pool:list(pool.map(check_base,sorted(supplied)))
        shutil.copytree(base,lib,copy_function=os.link,dirs_exist_ok=True)
    else:
        install_set(supplied)
    env=environment(a,lib);events=[]
    for i in range(a.rounds+1):
        raw=build/f"wrapper-{i:03d}.raw.log"
        start=time.monotonic()
        with raw.open("wb") as f:
            task=subprocess.run([bins/"lean","-j1","Unconditional/LLSUnconditional.lean"],cwd=lls,env=env,stdout=f,stderr=subprocess.STDOUT)
        event=dict(step=i,supplied=len(supplied),exit=task.returncode,wall_seconds=round(time.monotonic()-start,3),raw_sha256=sha(raw))
        events.append(event)
        if task.returncode==0:break
        error=raw.read_text();missing=re.search(r"of module ([^\s']+) does not exist",error)
        if not missing or missing[1] not in rows:
            event["classification"]="compiler stopped without a recognized missing provider module"
            if task.returncode<0:event["signal"]=signal.Signals(-task.returncode).name
            write(build/"progress.json",events)
            break
        module=missing[1]
        if i==0: assert module==initial_missing
        deps=closure(graph,module);needed=deps-supplied
        assert module in needed
        event.update(missing=module,project_closure=len(deps),additional=len(needed))
        write(build/"progress.json",events)
        if len(needed)>a.max_new or i==a.rounds:break
        if a.prefix_budget is not None:
            chosen=set();direct=[]
            for name in dict.fromkeys(graph[FIRST]):
                if name not in graph:continue
                next_missing=closure(graph,name)-supplied-chosen
                if len(chosen)+len(next_missing)>a.prefix_budget:break
                chosen.update(next_missing);direct.append(name)
            if module not in chosen:raise ValueError("Observed missing module lies outside the selected prefix")
            needed=chosen
            event.update(prefix_additions=len(chosen),prefix_direct_imports=direct)
            write(build/"progress.json",events)
        install_set(needed);supplied.update(needed)
    write(build/"result.json",dict(provider=REV,wrapper_sha256=WRAPPER,bootstrap_modules=starting_count,
          previous_result_sha256=sha(a.from_result) if a.from_result else None,
          limit_per_step=a.max_new,supplied_modules=sorted(supplied),events=events,
          initial_storage="verified prior library, hard-linked" if a.base_library else "recorded object store"))
    print(json.dumps(events))
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for key in ("work","previous","bin","lls"):p.add_argument("--"+key,type=Path,required=True)
    p.add_argument("--label",default="advance");p.add_argument("--max-new",type=int,default=500)
    p.add_argument("--from-result",type=Path)
    p.add_argument("--prefix-budget",type=int)
    p.add_argument("--rounds",type=int,default=6);p.add_argument("--jobs",type=int,default=4)
    p.add_argument("--fetch",action="store_true")
    p.add_argument("--base-library",type=Path)
    advance(p.parse_args())
