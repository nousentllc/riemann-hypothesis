"""Run one full provider or consumer export on an already provisioned, pinned checkout."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import time
from provider_restore import REV, sha, write
from probe_imports import WRAPPER
from replay_branches import inspect_roots

LLS_REV="649ccd812871bba1c41e7a9783ac267d4bdce574"
LEAN_REV="611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
PROVIDER="LFunction_ne_zero_of_half_lt_re"
ORIGINAL=["bach2_unconditional","miller2_unconditional"]
CLEANED=["FM06.Discharged.bach","FM06.Discharged.miller"]
BRIDGE="""import Main
import RemainingConsumers

namespace FM06.Discharged
theorem bach : Ankeny.BachSubgroupBound 2 :=
  FM06.FinalFinite.bach LFunction_ne_zero_of_half_lt_re
theorem miller : Miller.MillerStatement 2 :=
  FM06.FinalFinite.miller LFunction_ne_zero_of_half_lt_re
end FM06.Discharged
"""

def text(command,cwd=None,env=None):
    return subprocess.check_output(command,cwd=cwd,env=env,text=True).strip()

def checked_paths(repo,bin_dir,env):
    raw=text([bin_dir/"lake","env","printenv","LEAN_PATH"],repo,env)
    return [str((repo/p).resolve()) for p in raw.split(os.pathsep) if p]

def run(a):
    bins=a.bin.resolve();provider=a.provider.resolve();lls=a.lls.resolve();w=a.out.resolve()
    w.mkdir(parents=True,exist_ok=False)
    env=dict(os.environ,PATH=str(bins)+os.pathsep+os.environ["PATH"],LEAN_NUM_THREADS="1")
    for repo,commit in ((provider,REV),(lls,LLS_REV)):
        if text(["git","rev-parse","HEAD"],repo)!=commit:raise ValueError(str(repo)+" revision differs")
        subprocess.run(["git","diff","--quiet","HEAD","--"],cwd=repo,check=True)
    version=text([bins/"lean","--version"])
    if "4.36.0" not in version or LEAN_REV[:7] not in version: raise ValueError(version)
    original=lls/"Unconditional/LLSUnconditional.lean"
    if sha(original)!=WRAPPER:raise ValueError("Original wrapper mismatch")
    tools={b:sha(bins/b) for b in ("lean","lake","leanexport","leanchecker","con-ron")}
    paths=checked_paths(provider,bins,env)+checked_paths(lls,bins,env)+[str(p.resolve()) for p in a.w03_path]
    env["LEAN_PATH"]=os.pathsep.join([str(w),*dict.fromkeys(paths)])
    record=dict(stage=a.stage,provider=REV,lls=LLS_REV,wrapper_sha256=WRAPPER,version=version,tool_sha256=tools,steps={})
    def execute(label,cmd,cwd=w,to=None):
        stdout=to or w/(label+".log");stderr=w/(label+".stderr")
        start=time.monotonic()
        with stdout.open("wb") as out,stderr.open("wb") as err:
            p=subprocess.run(cmd,cwd=cwd,env=env,stdout=out,stderr=err)
        record["steps"][label]=dict(exit=p.returncode,wall_seconds=round(time.monotonic()-start,3),
          stdout_sha256=sha(stdout),stdout_bytes=stdout.stat().st_size,stderr_sha256=sha(stderr))
        write(w/"results.json",record)
        return p.returncode
    if execute("provider-build-lookup",[bins/"lake","build","--no-build","Main"],provider):
        raise RuntimeError("Complete pinned provider build required")
    if a.stage=="provider":
        mod="Main";names=[PROVIDER]
    elif a.stage=="original":
        names=ORIGINAL
        # Specify the original module name explicitly from its unchanged input path.
        mod="Unconditional.LLSUnconditional"
        out=w/"Unconditional/LLSUnconditional.olean";out.parent.mkdir(exist_ok=True)
        if execute("wrapper",[bins/"lean","-j1","-o",out,"Unconditional/LLSUnconditional.lean"],lls):raise RuntimeError("Wrapper compilation failed")
    else:
        mod="Discharged";names=CLEANED
        (w/"Discharged.lean").write_text(BRIDGE)
        if execute("bridge",[bins/"lean","-j1","-o","Discharged.olean","Discharged.lean"]):raise RuntimeError("Discharged bridge compilation failed")
    (w/"Readback.lean").write_text("import "+mod+"\n"+"".join("#check "+n+"\n#print axioms "+n+"\n" for n in names))
    if execute("readback",[bins/"lean","-j1","Readback.lean"]):raise RuntimeError("Readback failed")
    readback=(w/"readback.log").read_text()
    entries=dict(re.findall(r"^'(.+?)' depends on axioms:\s*\[([^\]]+)\]",readback,re.M))
    target_axioms={}
    for n in names:
        if n not in entries and "'"+n+"' does not depend on any axioms" not in readback:
            raise ValueError("Unrecognised axiom readback for "+n)
        target_axioms[n]=sorted(v.strip() for v in entries.get(n,"").split(",") if v.strip())
    record["target_axioms"]=target_axioms
    stream=w/"proof.ndjson"
    if execute("export",[bins/"leanexport",mod,"--",*names],to=stream):raise RuntimeError("Export failed")
    export=record["steps"]["export"]
    receipt=dict(command=["leanexport",mod,"--",*names],stream_sha256=export["stdout_sha256"],stream_bytes=export["stdout_bytes"])
    record["stream"]=inspect_roots(stream,receipt,set().union(*map(set,target_axioms.values())))
    write(w/"results.json",record)
    # Run both tools on the same read-only byte stream even when one declines it.
    stream.chmod(0o444)
    for label,args in (("leanchecker",["--from-export"]),("con-ron",["--verified","--jobs=1"])):
        execute(label,[bins/label,*args,stream.name])
    assert sha(stream)==record["steps"]["export"]["stdout_sha256"]
    record["terminal_acceptance"]={
      "leanchecker":record["steps"]["leanchecker"]["exit"]==0 and "Lean default kernel accepts the solution" in (w/"leanchecker.log").read_text(),
      "con-ron":record["steps"]["con-ron"]["exit"]==0 and "con-ron: accepted " in (w/"con-ron.log").read_text()}
    write(w/"results.json",record)
    if not all(record["terminal_acceptance"].values()):raise SystemExit(2)
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for name in ("bin","provider","lls","out"):p.add_argument("--"+name,type=Path,required=True)
    p.add_argument("--stage",choices=("provider","original","cleaned"),required=True)
    p.add_argument("--w03-path",type=Path,action="append",default=[])
    run(p.parse_args())
