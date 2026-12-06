"""Replay the arithmetic of the deliberately changed challenge expressions."""
import json
import re
import subprocess
import time
from challenge_env import AXIOMS, BIN, ENV, HERE, digest

ROOTS = {
    "RoundEndpoints": ["terminal_ne_neg_one", "inclusive_iff", "last_permitted_example", "unit_domain_example"],
    "StrictCutoff": ["strict_cutoff_iff", "strict_bach_iff"],
}

def check():
    results={}
    for module, names in ROOTS.items():
        roots=["FM06.Reader."+name for name in names]
        stages={}
        stream=HERE/(module+".ndjson")
        commands=[
            ("elaborate",[BIN/"lean","-j1","-o",module+".olean",module+".lean"]),
            ("export",[BIN/"leanexport",module,"--",*roots]),
            ("conron",[BIN/"con-ron","--verified",stream.name]),
            ("stock",[BIN/"leanchecker","--from-export",stream.name])
        ]
        for label,cmd in commands:
            out=stream if label=="export" else HERE/(module+"-"+label+".stdout")
            err=HERE/(module+"-"+label+".stderr")
            start=time.monotonic()
            with out.open("wb") as o,err.open("wb") as e:
                status=subprocess.call(cmd,env=ENV,cwd=HERE,stdout=o,stderr=e)
            stages[label]=dict(exit=status,elapsed_seconds=time.monotonic()-start,
                command=[cmd[0].name,*cmd[1:]],stdout_sha256=digest(out),stderr_sha256=digest(err))
            if status:raise ValueError(f"{module} {label} exited {status}")
            if label in ("stock","conron"):stages[label]["stream_sha256"]=digest(stream)
        axlog=(HERE/(module+"-elaborate.stdout")).read_text()
        closure={}
        for root in roots:
            match=re.search(r"^'"+re.escape(root)+r"' depends on axioms: \[([^\]]+)\]$",axlog,re.M)
            if not match:raise ValueError("Missing axiom readback for "+root)
            closure[root]=match[1].split(", ")
            if not set(closure[root])<=set(AXIOMS):raise ValueError(closure[root])
        msg=(HERE/(module+"-conron.stdout")).read_text().splitlines()
        declarations=[m[1] for line in msg if (m:=re.fullmatch(r"con-ron: accepted (\d+) declarations \(--verified\)",line))]
        if len(declarations)!=1 or (HERE/(module+"-stock.stdout")).read_text().splitlines().count("Lean default kernel accepts the solution")!=1:
            raise ValueError("Missing kernel verdict")
        h=digest(stream)
        if {stages[t]["stream_sha256"] for t in ("stock","conron")}!={h}:raise ValueError("Input changed")
        results[module]=dict(roots=closure,declarations=int(declarations[0]),bytes=stream.stat().st_size,
                             sha256=h,source_sha256=digest(HERE/(module+".lean")),stages=stages)
        (HERE/"endpoint-results.json").write_text(json.dumps(results,indent=2)+"\n")
if __name__=="__main__":check()
