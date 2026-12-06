"""Exercise the Lake project with disposable repository metadata and existing pinned compiled libraries."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import time
from challenge_env import BIN,HERE,PKGS,digest

def git(cwd,*args):
    return subprocess.check_output(["git","-C",str(cwd),*args],text=True).strip()

def run():
    packages=json.loads((HERE/"lake-manifest.json").read_text())["packages"]
    with tempfile.TemporaryDirectory(dir=HERE) as work:
        test=Path(work)
        top=test/".lake/packages";top.mkdir(parents=True)
        for name in ["lakefile.toml","lake-manifest.json","lean-toolchain","BoundStatements.lean","ClosedChallenge.lean","ConditionalChallenge.lean","ReaderBounds.lean","RoundEndpoints.lean","StrictCutoff.lean"]:
            shutil.copyfile(HERE/name,test/name)
        for row in packages:
            source=PKGS/row["name"];dest=top/row["name"]
            if git(source,"rev-parse","HEAD")!=row["rev"]:raise ValueError(row["name"])
            subprocess.run(["git","clone","-q","--local","--shared","--no-checkout",str(source),str(dest)],check=True)
            git(dest,"remote","set-url","origin",row["url"])
            git(dest,"checkout","--quiet","--detach",row["rev"])
            if git(dest,"status","--porcelain","--untracked-files=no"):raise ValueError("Dirty checkout "+row["name"])
            (dest/".lake").mkdir()
            (dest/".lake/build").symlink_to(source/".lake/build",target_is_directory=True)
        env=dict(os.environ,PATH=str(BIN)+os.pathsep+os.environ["PATH"],LEAN_SYSROOT=str(BIN.parent),
                 ELAN_TOOLCHAIN=str(BIN.parent),GIT_ALLOW_PROTOCOL="file")
        env.pop("LEAN_PATH",None)
        outdir=test/".lake/build/lib/lean"
        outdir.mkdir(parents=True)
        start=time.monotonic()
        commands=[]
        log=HERE/"lake-project-smoke.log"
        with log.open("w") as output:
            for module in ("BoundStatements","ClosedChallenge","ConditionalChallenge","ReaderBounds","RoundEndpoints","StrictCutoff"):
                cmd=[BIN/"lake","env","lean","-j1","-o",str(outdir.relative_to(test)/(module+".olean")),module+".lean"]
                commands.append([cmd[0].name,*cmd[1:]])
                result=subprocess.run(cmd,env=env,cwd=test,stdout=output,stderr=subprocess.STDOUT)
                if result.returncode:raise RuntimeError(module)
        (HERE/"lake-project-smoke.json").write_text(json.dumps(dict(commands=commands,exit=0,
            scope="Fresh project, nine clean detached checkouts at manifest pins, cached Mathlib objects; all six source modules independently elaborated",
            seconds=time.monotonic()-start,manifest=digest(test/"lake-manifest.json"),log_sha256=digest(log)),indent=2)+"\n")
if __name__=="__main__":run()
