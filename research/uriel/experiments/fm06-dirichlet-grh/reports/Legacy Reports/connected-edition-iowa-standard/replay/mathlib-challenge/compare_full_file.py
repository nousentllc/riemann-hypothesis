"""Run the official Lake comparator directly when the complete file and memory are available."""
import argparse
from pathlib import Path
import subprocess
from challenge_env import BIN,HERE,ENV,digest
from project_archived_stream import EXPECTED,SIZE

def run(solution: Path, reexport: bool):
    observed=digest(solution)
    print(f"Solution bytes {solution.stat().st_size}, SHA-256 {observed}",flush=True)
    if not reexport and (solution.stat().st_size!=SIZE or observed!=EXPECTED):
        raise ValueError("The supplied proof is not the discharged two-root stream recorded for this experiment")
    cmd=[BIN/"lake","comparator","--config","ClosedChallenge.json","--challenge-from-export","ClosedChallenge.ndjson",
         "--solution-from-export",str(solution.resolve())]
    subprocess.run(cmd,env=ENV,cwd=HERE,check=True)
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("solution",type=Path);p.add_argument("--reexport",action="store_true")
    args=p.parse_args();run(args.solution,args.reexport)
