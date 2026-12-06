"""Build an independent challenge in an import path containing only this directory and Mathlib's graph."""
import hashlib
import json
import os
import subprocess
from pathlib import Path

HERE=Path(__file__).resolve().parent
LOCAL=HERE.parent/"FM06_2026-11-30/private_sources"
BIN=Path(os.environ.get("FM06_LEAN_BIN",LOCAL/"lean-4.36.0-darwin_aarch64/bin")).resolve()
PKGS=Path(os.environ.get("FM06_MATHLIB_PACKAGES",LOCAL/"lls-grh-649ccd812871bba1c41e7a9783ac267d4bdce574/.lake/packages")).resolve()
MATH=PKGS/"mathlib"
deps=[pkg["name"] for pkg in json.loads((MATH/"lake-manifest.json").read_text())["packages"]]
lib=[HERE,*[PKGS/n/".lake/build/lib/lean" for n in ("mathlib",*deps)]]
ENV=dict(os.environ,PATH=str(BIN)+os.pathsep+os.environ["PATH"],LEAN_SYSROOT=str(BIN.parent),
         LEAN_PATH=os.pathsep.join(map(str,lib)),LEAN_NUM_THREADS="1")
PRIMITIVES="Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam".split()
AXIOMS=["propext","Quot.sound","Classical.choice"]
def digest(p):
    with p.open("rb") as f:return hashlib.file_digest(f,"sha256").hexdigest()
def build():
    for name in ("BoundStatements","ClosedChallenge","ConditionalChallenge"):
        subprocess.run([BIN/"lean","-j1","-o",name+".olean",name+".lean"],env=ENV,cwd=HERE,check=True)
        if name=="BoundStatements":continue
        ns="FM06.ProviderReplay" if name=="ClosedChallenge" else "FM06.FinalFinite"
        config=dict(challenge_module=name,solution_module="DischargedApplications" if name=="ClosedChallenge" else "RemainingConsumers",
                    theorem_names=[ns+".bach",ns+".miller"],permitted_axioms=AXIOMS)
        (HERE/(name+".json")).write_text(json.dumps(config,indent=2)+"\n")
        with (HERE/(name+".ndjson")).open("wb") as out:
            subprocess.run([BIN/"leanexport",name,"--",*config["theorem_names"],"Quot","Quot.mk","Quot.lift","Quot.ind",*AXIOMS,*PRIMITIVES],env=ENV,cwd=HERE,stdout=out,check=True)
if __name__=="__main__":build()
