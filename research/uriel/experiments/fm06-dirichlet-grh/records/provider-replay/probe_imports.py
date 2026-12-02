"""Restore the unresolved transitive imports revealed by the original Lean wrapper."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time
from provider_restore import BASE, FIRST, LEANTAR, MANIFEST, fetch, load, manifest, sha, write

WRAPPER="d0455ece9203cc5f868669a53d47302a2b2dbb8f376758f36ce3473f17920693"
LEAN="a4c5d3dfc1672faf014e59bd17724035259ff0d22a4ffbdf5a75e142f564817e"
LLS="1dfecfcf4a297f1e1dc4350192372834736c37edce014b7768a8465a4ef10189"
CLASS="Development.AbelianVarietyTheory.Proofs.HomogeneousIdeals.DedekindZetaEqSumRealEisenstein"
def link_module(work,lib,module,filename):
    for f in (work/"objects"/filename[:-5]/"lib").iterdir():
        dest=lib.joinpath(*module.split(".")[:-1],f.name)
        dest.parent.mkdir(parents=True,exist_ok=True)
        if not dest.exists(): os.link(f,dest)
        else: assert sha(dest)==sha(f)
def environment(a,lib):
    base=a.previous.resolve()
    lls=a.lls.resolve()
    bins=a.bin.resolve()
    env=dict(os.environ,PATH=str(bins)+os.pathsep+os.environ["PATH"],LEAN_NUM_THREADS="1")
    dependencies=subprocess.check_output([bins/"lake","env","printenv","LEAN_PATH"],cwd=lls,env=env,text=True).strip().split(os.pathsep)
    cls=base/"w02-class/.lake/build/lib/lean"
    prefix=[lib,base/"w02-build",cls]
    env["LEAN_PATH"]=os.pathsep.join(map(str,prefix+[ (lls/path).resolve() for path in dependencies]))
    return env
def main(a):
    w=a.work.resolve();base=a.previous.resolve();bins=a.bin.resolve();lls=a.lls.resolve()
    inputs=base/"w02-inputs"; ref=load(base/"w02-wrapper-postbuild/probe-result.json")
    assert sha(bins/"lean")==LEAN and sha(bins/"leantar")==LEANTAR
    assert sha(lls/"Unconditional/LLSUnconditional.lean")==WRAPPER
    assert sha(lls/".lake/build/lib/lean/LLS.olean")==ref["lls_object_sha256"]==LLS
    assert sha(base/"w02-build/Statements.olean")==ref["statement_object_sha256"]
    class_obj=(base/"w02-class/.lake/build/lib/lean").joinpath(*CLASS.split(".")).with_suffix(".olean")
    assert sha(class_obj)==ref["source_built_class_object_sha256"]
    rows=manifest(inputs);lib=(w/"probe"/a.label/"lib");lib.mkdir(parents=True,exist_ok=True)
    # Resolve a missing namespace to a specific object path in Lean's first matching root.
    for namespace in {m.split(".")[0] for m in rows if "." in m}:
        (lib/namespace).mkdir(exist_ok=True)
    directory=lib.parent; env=environment(a,lib)
    log_path=directory/"progress.jsonl"
    if log_path.exists(): raise ValueError("Use a fresh probe label")
    supplied={}
    def supply(module):
        if module in supplied: raise ValueError("already supplied "+module)
        value=fetch(module,rows[module],inputs,w,bins,a.fetch)
        if module in ref["restored_inputs"]: assert ref["restored_inputs"][module]["sha256"]==value["archive_sha256"]
        link_module(w,lib,module,value["filename"])
        supplied[module]=dict(file=value["filename"],sha256=value["archive_sha256"],bytes=value["archive_bytes"])
    for module in ref["restored_inputs"]: supply(module)
    events=[]
    for step in range(a.rounds+1):
        start=time.monotonic()
        result=subprocess.run([bins/"lean","-j1","Unconditional/LLSUnconditional.lean"],cwd=lls,env=env,
                              stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        raw=result.stdout
        (directory/f"wrapper-{step:03d}.raw.log").write_bytes(raw)
        msg=raw.decode(errors="replace")
        m=re.search(r"of module ([^\s']+) does not exist",msg)
        if result.returncode and (not m or m[1] not in rows):
            raise ValueError(msg[:1000])
        missing=m[1] if m else None
        if step==0: assert missing==ref["missing_name"]==FIRST
        event=dict(step=step,provider_modules=len(supplied),exit=result.returncode,
                   wall_seconds=round(time.monotonic()-start,3),missing=missing,raw_sha256=hashlib.sha256(raw).hexdigest())
        if missing: event["diagnostic"]=re.sub(r"object file '[^']+'","object file '<local object path>'",next(s for s in msg.splitlines() if "error:" in s))
        with log_path.open("a") as f: f.write(json.dumps(event,ensure_ascii=False)+"\n")
        events.append(event)
        if result.returncode==0 or step==a.rounds: break
        if step==1 and a.preload:
            preload=load(a.preload)
            assert missing in preload
            for n in preload:
                if n not in supplied:
                    filename=rows[n][1]
                    row=load(w/"measurements"/(filename+".json"))
                    assert row["module"]==n and row["archive_sha256"]==rows[n][2]
                    link_module(w,lib,n,filename)
                    supplied[n]=dict(file=filename,sha256=rows[n][2],bytes=row["archive_bytes"])
        else: supply(missing)
    write(directory/"result.json",dict(lean_sha256=LEAN,leantar_sha256=LEANTAR,wrapper_sha256=WRAPPER,
          provider_manifest_sha256=MANIFEST,lls_object_sha256=LLS,command=["lean","-j1","Unconditional/LLSUnconditional.lean"],
          class_object_sha256=ref["source_built_class_object_sha256"],statement_object_sha256=ref["statement_object_sha256"],
          supplied=supplied,events=events))
    print(json.dumps(events[-1],ensure_ascii=False))
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for k in ["previous","lls","work","bin"]:p.add_argument("--"+k,type=Path,required=True)
    p.add_argument("--rounds",type=int,required=True);p.add_argument("--label",required=True);p.add_argument("--fetch",action="store_true")
    p.add_argument("--preload",type=Path)
    main(p.parse_args())
