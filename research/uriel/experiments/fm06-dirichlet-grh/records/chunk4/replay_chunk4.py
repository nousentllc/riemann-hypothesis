"""Replay the original chunk-4 field after preparing the verified six-chunk build."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("bin", "lls", "lower", "prior11", "prior12", "prior13", "prior14", "work"):
        p.add_argument(f"--{name}", type=Path, required=True)
    p.add_argument("--prepare-only", action="store_true")
    p.add_argument("--order-only", action="store_true", help="Replay the modular-order pilot proofs")
    args = p.parse_args()
    args = {k: v.resolve() if isinstance(v, Path) else v for k, v in vars(args).items()}
    source = Path(__file__).resolve().parent
    pins = json.loads((source / "chunk4-inputs.json").read_text())
    for area, folder in (("binaries", "bin"), ("upstream", "lls"), ("lower", "lower")):
        for name, expected in pins[area].items():
            if digest(args[folder] / name) != expected:
                raise ValueError(f"Input differs from recorded {area} file {name}")
    work = args["work"]
    work.mkdir(parents=True, exist_ok=False)
    for path in source.iterdir():
        if path.is_file() and (path.suffix in {".lean", ".py"} or path.name == "chunk4-layout.json"):
            shutil.copyfile(path, work / path.name)
    if args["prepare_only"]:
        print(f"Staged {len(list(work.glob('*.lean')))} Lean source files after checking all input hashes.")
        return
    env = {**os.environ, "FM06_LEAN_BIN": str(args["bin"]), "FM06_LLS_CHECKOUT": str(args["lls"]),
           "FM06_LIGHT_BUILD": str(args["lower"]), "FM06_LOWER_BUILD": str(args["lower"]),
           **{f"FM06_CHUNK{n}_BUILD": str(args[f"prior{n}"]) for n in range(11,15)}}
    if args["order_only"]:
        for name in ("OrderWitness", "OrderPilot529", "OrderReach529", "OrderPrimitive", "OrderLargeStages4"):
            subprocess.run([sys.executable, "check.py", name, "1200", "lean", "-o",
                            name + ".olean", name + ".lean"], cwd=work, env=env, check=True)
        return
    for name in ("LowerNumeric", "SeedLift", "LowerUnified", "LowerSeedArithmetic", "LowerExtended"):
        if not (args["lower"] / (name + ".olean")).is_file():
            raise FileNotFoundError(f"Replay the main lower-schedule source first to obtain {name}.olean")
    subprocess.run([sys.executable, "finish_chunk4.py"], cwd=work, env=env, check=True)
    subprocess.run([sys.executable, "check_consumers4.py", "--template",
                    str(args["prior11"] / "Consumers11.lean"), "--previous",
                    str(args["lower"] / "axiom-delta.json")], cwd=work, env=env, check=True)


if __name__ == "__main__":
    main()
