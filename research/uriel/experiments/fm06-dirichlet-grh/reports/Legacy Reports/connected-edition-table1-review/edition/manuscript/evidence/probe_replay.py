"""Generate a diagnostic driver from the pinned stock sources and run two tiny controls."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def main(a):
    b=a.bin.resolve()
    src=b.parent/"src/lean"
    replay_src=src/"Lean/Replay.lean"
    checker_src=src/"LeanChecker.lean"
    w=a.work.resolve()
    w.mkdir(exist_ok=True,parents=True)
    payload=replay_src.read_text().split("namespace Lean.Kernel.Environment\n",1)[1].split("\nend Kernel.Environment\n",1)[0]
    add='''def tracedNames : Declaration → List Name
  | .axiomDecl d => [d.name]
  | .defnDecl d => [d.name]
  | .thmDecl d => [d.name]
  | .opaqueDecl d => [d.name]
  | .mutualDefnDecl ds => ds.map (·.name)
  | .inductDecl _ _ ds _ => ds.map (·.name)
  | .quotDecl => [`Quot]

def addDecl (d : Declaration) : M Unit := do
  mark "enter" (tracedNames d)'''
    payload=payload.replace("def addDecl (d : Declaration) : M Unit := do",add)
    payload=payload.replace("| .ok env => modify fun s => { s with env := env }","| .ok env => do\n    modify fun s => { s with env }\n    mark \"leave\" (tracedNames d)")
    payload=payload.replace("      checkPostponedConstructors\n      checkPostponedRecursors","      mark \"constructors\" []\n      checkPostponedConstructors\n      mark \"recursors\" []\n      checkPostponedRecursors")
    check=checker_src.read_text().split("def checkExport",1)[1].split("\nunsafe def checkOlean",1)[0]
    check="def checkExport"+check
    check=check.replace("    let exportEnv ←","    mark \"parse-start\" []\n    let exportEnv ←").replace("    let env ←","    mark \"parse-end\" []\n    let env ←")
    check=check.replace("kernelEnv.replay kernelConstMap","FM06.Instrumented.replay kernelConstMap kernelEnv").replace("      let verifyTargets","      mark \"quotient-postcheck\" []\n      let verifyTargets")
    head='''/- Instrumented derivative of Lean/Replay.lean and LeanChecker.lean,
Copyright (c) 2023 Kim Morrison, authors Kim Morrison and Sebastian Ullrich.
Distributed under Apache 2.0. This diagnostic driver uses the installed kernel. -/
import Lean.CoreM
import Lean.AddDecl
import Lean.Util.FoldConsts
import LeanExport.Parse
open Lean
namespace FM06.Instrumented

def mark (phase : String) (names : List Name) : IO Unit := do
  let err ← IO.getStderr
  let record := Json.mkObj [("phase", toJson phase), ("monotonic_ms", toJson (← IO.monoMsNow)), ("names", toJson (names.map toString))]
  err.putStrLn record.compress
  err.flush

'''
    source=w/'ReplayProbe.lean'
    source.write_text(head+payload+'\nend FM06.Instrumented\nopen FM06.Instrumented\n\ndef println (msg : String) (silent : Bool) : IO Unit := unless silent do IO.println msg\n'+check+'\ndef main (args : List String) : IO UInt32 := checkExport args false\n')
    env=dict(os.environ,LEAN_SYSROOT=str(b.parent),LEAN_NUM_THREADS="1")
    result={"replay_source_sha256":digest(replay_src),"checker_source_sha256":digest(checker_src),"instrumented_source_sha256":digest(source),"lean_sha256":digest(b/"lean"),"stock_sha256":digest(b/"leanchecker"),"tests":{}}
    assert "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" in subprocess.check_output([b/"lean","--version"],text=True)
    for label,path in [("good",a.good),("bad",a.bad)]:
        row={}
        for name,cmd in [("stock",[b/"leanchecker","--from-export",path.resolve()]),("probe",[b/"lean","-j1","--run",source.name,path.resolve()])]:
            with (w/(label+"-"+name+".stdout")).open("wb") as f,(w/(label+"-"+name+".stderr")).open("wb") as err:
                ret=subprocess.run(cmd,cwd=w,env=env,stdout=f,stderr=err)
            out=(w/(label+"-"+name+".stdout")).read_text()
            if ret.returncode!=(0 if label=="good" else 1) or ("accepts the solution" if label=="good" else "rejects the solution") not in out:
                raise RuntimeError((name,ret.returncode,out[:1500],(w/(label+"-"+name+".stderr")).read_text()[:800]))
            row[name]=ret.returncode
        events=[json.loads(l) for l in (w/(label+"-probe.stderr")).read_text().splitlines() if l.startswith("{")]
        phases=[r["phase"] for r in events]
        assert phases[:2]==["parse-start","parse-end"] and "enter" in phases
        if label=="good":assert phases[-3:]==["constructors","recursors","quotient-postcheck"] and phases.count("enter")==phases.count("leave")
        else:assert phases[-1]=="enter"
        row.update(events=len(events),input_sha256=digest(path),last_event=events[-1])
        result["tests"][label]=row
    (w/"probe-control.json").write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result["tests"]))
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for name in ("work","bin","good","bad"):p.add_argument("--"+name,type=Path,required=True)
    main(p.parse_args())
