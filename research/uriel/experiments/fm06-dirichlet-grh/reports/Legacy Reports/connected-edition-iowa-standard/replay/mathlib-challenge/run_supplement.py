"""Compare the complete Lake primitive list with a separately identified export of pinned Init."""
import json
import subprocess
import time
from challenge_env import AXIOMS, BIN, ENV, HERE, PRIMITIVES, digest

def run():
    subprocess.run([BIN/"lean","-j1","-o","PrimitivePrelude.olean","PrimitivePrelude.lean"],cwd=HERE,env=ENV,check=True)
    supplement=HERE/"PrimitivePrelude.ndjson"
    with supplement.open("wb") as output:
        subprocess.run([BIN/"leanexport","PrimitivePrelude","--","Quot","Quot.mk","Quot.lift","Quot.ind",*AXIOMS,*PRIMITIVES],
                       cwd=HERE,env=ENV,stdout=output,check=True)
    log=HERE/"supplemented-comparison.log"
    cmd=[BIN/"lean","-j1","--run","CheckSupplement.lean","ClosedChallenge.ndjson","closed-statement-records.ndjson",supplement.name,*PRIMITIVES]
    begin=time.monotonic()
    with log.open("w") as output:
        outcome=subprocess.run(cmd,cwd=HERE,env=ENV,stdout=output,stderr=subprocess.STDOUT)
    record=dict(exit=outcome.returncode,accepted=outcome.returncode==0 and "all 26 primitives" in log.read_text(),
                elapsed_seconds=time.monotonic()-begin,command=[cmd[0].name,*cmd[1:]],log_sha256=digest(log),
                input_sha256={name:digest(HERE/name) for name in (cmd[4],cmd[5],supplement.name,"CheckSupplement.lean")})
    (HERE/"supplemented-comparison.json").write_text(json.dumps(record,indent=2)+"\n")
    if not record["accepted"]:raise SystemExit(1)
if __name__=="__main__":run()
