"""Regenerate the packed certificate source in a fresh directory and compare bytes."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys


def digest(path):
    with path.open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--uniform", required=True, type=Path)
    cli.add_argument("--pilot", required=True, type=Path)
    cli.add_argument("--work", required=True, type=Path)
    args = cli.parse_args()
    source = Path(__file__).resolve().parent
    expected = json.loads((source / "regenerated-lower.json").read_text())
    uniform, pilot = (path.resolve(strict=True) for path in (args.uniform,args.pilot))
    work = args.work.resolve()
    work.mkdir(exist_ok=False, parents=True)
    for pattern in ("survey[5-9].json", "survey10.json", "seeds[5-7].json"):
        for path in source.glob(pattern):
            shutil.copy2(path, work / path.name)
    command = [sys.executable, str(source / "generate.py"), str(uniform), str(pilot)]
    common = ["--packed", "--prefix", "CertifiedFamily"]
    subprocess.run([*command, "10", "9", "8", "--batch", "12", *common], cwd=work, check=True)
    subprocess.run([*command, "7", "6", "5", "--batch", "13", "--seed-lift", *common], cwd=work, check=True)
    observed = {name: digest(work / name) for name in expected}
    for name, want in expected.items():
        if observed[name] != want:
            raise ValueError(f"{name} has SHA-256 {observed[name]} rather than {want}")
    print(f"Regenerated and matched {len(observed)} certificate source and witness files.")


if __name__ == "__main__":
    main()
