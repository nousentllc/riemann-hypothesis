import json, os, subprocess, sys, time
from pathlib import Path
from challenge_env import HERE,BIN,ENV,AXIOMS,PRIMITIVES,digest

def run():
    paths=os.environ.get("FM06_SOLUTION_LEAN_PATH")
    if paths is None:
        sys.path.insert(0,str(HERE.parent/"FM06_W02_Provider_2026-12-02/iowa-standard-20261204/applications"))
        from prepare_objects import support_dirs
        paths=os.pathsep.join(map(str,support_dirs()))
    env=dict(ENV,LEAN_PATH=ENV["LEAN_PATH"]+os.pathsep+paths)
    solution=HERE/"ConditionalSolution.ndjson"
    config=json.loads((HERE/"ConditionalChallenge.json").read_text())
    cmd=[BIN/"leanexport","RemainingConsumers","--",*config["theorem_names"],"Quot","Quot.mk","Quot.lift","Quot.ind",*AXIOMS,*PRIMITIVES]
    if "--reuse" not in sys.argv:
        with solution.open("wb") as out:
            subprocess.run(cmd,env=env,cwd=HERE,stdout=out,check=True)
    elif digest(solution)!=json.loads((HERE/"macos-sandbox-preflight.json").read_text())["solution_sha256"]:
        raise ValueError("Existing export changed")

    cmd=[BIN/"lake","comparator","--config","ConditionalChallenge.json","--challenge-from-export","ConditionalChallenge.ndjson","--solution-from-export",solution.name]
    if sys.platform=="darwin":
        # Both files already exist. No project configuration, package build or solution code is executed.
        cmd.append("--inadvisably-no-sandbox")
    begin=time.monotonic()
    with (HERE/"conditional-comparator.log").open("w") as out:
        code=subprocess.call(cmd,cwd=HERE,env=ENV,stdout=out,stderr=subprocess.STDOUT)
    msg=(HERE/"conditional-comparator.log").read_text()
    info=dict(command=[Path(cmd[0]).name,*cmd[1:]],elapsed_seconds=time.monotonic()-begin,exit=code,
              accepted=(code==0 and "Your solution is okay!" in msg),challenge_sha256=digest(HERE/"ConditionalChallenge.ndjson"),
              solution_sha256=digest(solution),solution_bytes=solution.stat().st_size,binary_sha256=digest(BIN/"lake"))
    (HERE/"conditional-comparator.json").write_text(json.dumps(info,indent=2)+"\n")
    print(msg)
    if not info["accepted"]:sys.exit(1)
if __name__=="__main__":run()
