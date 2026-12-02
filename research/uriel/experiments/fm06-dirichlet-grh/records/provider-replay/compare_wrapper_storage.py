"""Run the unchanged Lean wrapper on matched expanded and transparently compressed inputs."""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import re
import shutil
import signal

from probe_imports import LEAN, LLS, WRAPPER, environment
from provider_restore import HEADERS, REV, closure, load, sha, write
from replay_branches import measured


def save_expanded_continuation(work,output):
    compared=load(output/"result.json")
    cond=compared["conditions"]["expanded"]
    parent=work/"probe/vanishing-frontier/result.json"
    additions=work/"join-modules.json"
    if "missing" not in cond:return
    assert compared["previous_result_sha256"]==sha(parent) and compared["module_list_sha256"]==sha(additions)
    names=set(load(parent)["supplied_modules"])|set(load(additions))
    assert len(names)==compared["supplied"]
    event=dict(step=0,supplied=len(names),missing=cond["missing"],exit=cond["measurement"]["exit"],
               project_closure=cond["project_closure"],additional=cond["additional"],
               wall_seconds=cond["measurement"]["wall_seconds"],raw_sha256=cond["measurement"]["log_sha256"])
    write(output/"expanded-continuation.json",dict(provider=REV,wrapper_sha256=WRAPPER,
          measured_comparison_sha256=sha(output/"result.json"),condition="expanded",supplied_modules=sorted(names),events=[event]))


def expanded_overlay(src, dest):
    dest.mkdir(parents=True, exist_ok=False)
    counts=Counter()
    for root,dirs,names in os.walk(src):
        relative=Path(root).relative_to(src)
        output=dest/relative
        for dirname in dirs:
            (output/dirname).mkdir(exist_ok=True)
        for name in names:
            original=Path(root)/name
            target=output/name
            if original.stat().st_flags & 0x20:
                with original.open("rb") as source,target.open("xb") as copy:
                    shutil.copyfileobj(source,copy,1024*1024)
                if original.stat().st_size!=target.stat().st_size or sha(original)!=sha(target):
                    raise ValueError("Expanded object differs: "+str(relative/name))
                if target.stat().st_flags & 0x20:
                    raise ValueError("Expected a plain data file")
                counts.update(expanded_files=1,expanded_bytes=target.stat().st_size)
            else:
                os.link(original,target)
                if not original.samefile(target):raise ValueError("Unchanged object differs")
                counts.update(shared_plain_files=1)
    return dict(counts)


def run(a):
    for k in ("work","previous","lls","bin","out"):
        setattr(a,k,getattr(a,k).resolve())
    if a.continuation_only:
        save_expanded_continuation(a.work,a.out)
        return
    if (a.out/"result.json").exists():raise FileExistsError("Use a fresh comparison directory")
    a.out.mkdir(parents=True,exist_ok=True)
    compact=a.work/"probe/join-compact/lib"
    if sha(a.bin/"lean")!=LEAN or sha(a.lls/"Unconditional/LLSUnconditional.lean")!=WRAPPER:
        raise ValueError("Compiler or wrapper mismatch")
    if sha(a.lls/".lake/build/lib/lean/LLS.olean")!=LLS:raise ValueError("LLS build mismatch")
    h=a.previous/"w02-graph/import-headers.jsonl"
    if sha(h)!=HEADERS:raise ValueError("Graph differs")
    with h.open() as f:graph=dict(map(json.loads,f))
    parent=load(a.work/"probe/vanishing-frontier/result.json")
    additions=load(a.work/"join-modules.json")
    supplied=set(parent["supplied_modules"])|set(additions)
    assert len(supplied)==len(parent["supplied_modules"])+len(additions)
    for n in supplied:
        if not (compact/Path(*n.split("."))).with_suffix(".olean").is_file():
            raise FileNotFoundError(n)
    expanded=a.out/"expanded-lib"
    control=expanded_overlay(compact,expanded)
    record=dict(provider=REV,wrapper_sha256=WRAPPER,lean_sha256=LEAN,lls_olean_sha256=LLS,
                previous_result_sha256=sha(a.work/"probe/vanishing-frontier/result.json"),
                module_list_sha256=sha(a.work/"join-modules.json"),supplied=len(supplied),
                compact_install_sha256=sha(a.work/"compression-control/join-frontier/result.json"),
                matched_overlay=control,conditions={})
    write(a.out/"setup.json",record)
    for label,lib in (("expanded",expanded),("compact-repeat",compact)):
        evidence=a.out/label
        evidence.mkdir(exist_ok=False)
        env=environment(a,lib)
        rc=measured("wrapper",[a.bin/"lean","-j1","Unconditional/LLSUnconditional.lean"],a.lls,env,evidence,check=False)
        output=(evidence/"wrapper.log").read_text()+(evidence/"wrapper.stderr").read_text()
        diag=output.replace(str(a.work.parent),"<workspace>")
        result=dict(measurement=rc,diagnostic=diag)
        m=re.search(r"of module ([^\s']+) does not exist",output)
        if m and m[1] in graph:
            deps=closure(graph,m[1])
            result.update(missing=m[1],project_closure=len(deps),additional=len(deps-supplied))
        if rc["exit"]<0:result["signal"]=signal.Signals(-rc["exit"]).name
        record["conditions"][label]=result
        write(a.out/"progress.json",record)
    write(a.out/"result.json",record)
    save_expanded_continuation(a.work,a.out)
    print(json.dumps({k:{c:v for c,v in cond.items() if c!="measurement"}|{"exit":cond["measurement"]["exit"]}
                      for k,cond in record["conditions"].items()}))


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    for arg in ("work","previous","lls","bin","out"):
        parser.add_argument("--"+arg,required=True,type=Path)
    parser.add_argument("--continuation-only",action="store_true")
    run(parser.parse_args())
