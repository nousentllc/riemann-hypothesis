"""Replay a named Lean module against the original FM-06 pinned checkout."""
import json
import os
from pathlib import Path
import resource
import subprocess
import sys
import time

def main():
    here = Path(__file__).resolve().parent
    private = here.parent / "FM06_2026-11-30/private_sources"
    toolchain = Path(os.environ.get("FM06_LEAN_BIN", private / "lean-4.36.0-darwin_aarch64/bin")).resolve()
    upstream = Path(os.environ.get("FM06_LLS_CHECKOUT", private / "lls-grh-649ccd812871bba1c41e7a9783ac267d4bdce574")).resolve()
    env = dict(os.environ, PATH=str(toolchain) + os.pathsep + os.environ["PATH"],
               LEAN_NUM_THREADS="2")
    path = subprocess.check_output([str(toolchain / "lake"), "env", "printenv", "LEAN_PATH"],
                                   cwd=upstream,env=env,text=True).strip()
    prior = Path(os.environ.get("FM06_CHUNK12_BUILD", here.parent / "FM06_W03_uniform_run")).resolve()
    env["LEAN_PATH"] = os.pathsep.join([str(here), str(Path(os.environ.get("FM06_LIGHT_BUILD", here.parent / "FM06_W03_light_run")).resolve()), str(Path(os.environ.get("FM06_LOWER_BUILD",here.parent / "FM06_W03_lower_run")).resolve()), str(Path(os.environ.get("FM06_CHUNK11_BUILD",here.parent/"FM06_W03_chunk11_run")).resolve()), str(Path(os.environ.get("FM06_CHUNK13_BUILD",here.parent/"FM06_W03_chunk13_run")).resolve()), str(Path(os.environ.get("FM06_CHUNK14_BUILD", here.parent / "FM06_W03_dyadic_run")).resolve()), str(prior)] + [
        str((upstream / entry).resolve()) for entry in path.split(os.pathsep) if entry])
    label, timeout, *args = sys.argv[1:]
    cmd = [str(toolchain / args[0]), *args[1:]]
    start = time.monotonic()
    with (here / (label + ".log")).open("wb") as out:
        try:
            status = subprocess.run(cmd,cwd=here,env=env,stdout=out,stderr=None if args[0]=="leanexport" else subprocess.STDOUT,timeout=int(timeout)).returncode
        except subprocess.TimeoutExpired:
            status = 124
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    receipt = {"command":args,"exit":status,"wall_seconds":time.monotonic()-start,
               "cpu_seconds_including_path_lookup":usage.ru_utime+usage.ru_stime,
               "max_rss_bytes":usage.ru_maxrss,"timeout_seconds":int(timeout)}
    (here / (label+".json")).write_text(json.dumps(receipt,indent=2)+"\n")
    print(receipt)
    raise SystemExit(status)
if __name__=="__main__":
    main()
