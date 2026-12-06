"""Check three independent formulations using both pinned export kernels."""
import json
import subprocess
import time
from challenge_env import HERE,BIN,ENV,digest

def run():
    results={}
    stream=HERE/"ReaderBounds.ndjson"
    roots=["FM06.Reader."+n for n in ("naturalBach_iff","generation_iff","integerMiller_iff")]
    for label,cmd in (("reader-elaboration",[BIN/"lean","-j1","-o","ReaderBounds.olean","ReaderBounds.lean"]),
                      ("reader-export",[BIN/"leanexport","ReaderBounds","--",*roots]),
                      ("reader-stock",[BIN/"leanchecker","--from-export",stream.name]),
                      ("reader-conron",[BIN/"con-ron","--verified",stream.name])):
        out=stream if label=="reader-export" else HERE/(label+".stdout")
        err=HERE/(label+".stderr")
        start=time.monotonic()
        with out.open("wb") as stdout,err.open("wb") as stderr:
            status=subprocess.call(cmd,cwd=HERE,env=ENV,stdout=stdout,stderr=stderr)
        row=dict(exit=status,cmd=[cmd[0].name,*cmd[1:]],seconds=time.monotonic()-start,stdout_sha256=digest(out),stderr_sha256=digest(err))
        if label in ("reader-stock","reader-conron"):row["post_sha256"]=digest(stream)
        results[label]=row
        if status:raise RuntimeError(out.read_text()[:3000]+err.read_text()[:1000])
    import re
    if (HERE/"reader-stock.stdout").read_text().splitlines().count("Lean default kernel accepts the solution")!=1:
        raise ValueError("Missing stock verdict")
    out=(HERE/"reader-conron.stdout").read_text()
    declarations=re.findall(r"^con-ron: accepted (\d+) declarations \(--verified\)$",out,re.M)
    if len(declarations)!=1:raise ValueError("Missing con-ron verdict")
    proof_hash=digest(stream)
    if any(results[stage]["post_sha256"]!=proof_hash for stage in ("reader-stock","reader-conron")):raise ValueError("Input changed")
    (HERE/"reader-results.json").write_text(json.dumps(dict(roots=roots,stream_sha256=proof_hash,bytes=stream.stat().st_size,
        declarations=int(declarations[0]),source_sha256=digest(HERE/"ReaderBounds.lean"),stages=results),indent=2)+"\n")
if __name__=="__main__":run()
