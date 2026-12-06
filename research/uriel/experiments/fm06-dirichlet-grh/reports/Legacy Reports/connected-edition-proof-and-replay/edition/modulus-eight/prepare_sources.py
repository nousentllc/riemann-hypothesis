"""Fetch the pinned LLS tree and its manifest dependencies into a reader's checkout."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

LLS = "https://github.com/senamakel/lls-grh.git"
RECOVERY = "https://github.com/senamakel/conjectures-lean.git"
PINS = json.loads(Path(__file__).with_name("source-pins.json").read_text())
ROOT_REV = next(row["commit"] for row in PINS if row["project"] == "LLS")


def git(path, *args):
    return subprocess.check_output(["git", "-C", str(path), *args], text=True).strip()


def checkout(path, origin, source, rev, verify_only):
    if not path.exists() and not verify_only:
        path.parent.mkdir(parents=True, exist_ok=True)
        with TemporaryDirectory(dir=path.parent) as tmp:
            fresh = Path(tmp) / "checkout"
            subprocess.run(["git", "init", "-q", str(fresh)], check=True)
            git(fresh, "remote", "add", "origin", origin)
            git(fresh, "fetch", "-q", "--depth=1", source, rev)
            git(fresh, "checkout", "-q", "--detach", rev)
            fresh.rename(path)
    if not (path / ".git").exists() or git(path, "rev-parse", "HEAD") != rev:
        raise ValueError(f"{path} must be a Git checkout at {rev}")
    if git(path, "status", "--porcelain", "--untracked-files=normal"):
        raise ValueError(f"Reader checkout has additional or modified files: {path}")


def prepare(path, verify_only):
    checkout(path, LLS, LLS, ROOT_REV, verify_only)
    manifest = path / "lake-manifest.json"
    expected = next(row["sha256"] for row in PINS if row["file"] == manifest.name)
    if hashlib.sha256(manifest.read_bytes()).hexdigest() != expected:
        raise ValueError("The LLS dependency manifest digest differs")
    records = json.loads(manifest.read_text())["packages"]
    for record in records:
        name, url, rev = record["name"], record["url"], record["rev"]
        source = RECOVERY if name in {"Ankeny", "Miller"} else url
        checkout(path / ".lake" / "packages" / name, url, source, rev, verify_only)
    for row in PINS:
        owner = path if row["project"] == "LLS" else path / ".lake" / "packages" / row["project"]
        if hashlib.sha256((owner / row["file"]).read_bytes()).hexdigest() != row["sha256"]:
            raise ValueError(f"Source digest differs: {row['project']}/{row['file']}")
    print(f"Verified LLS {ROOT_REV}, {len(records)} dependency commits and {len(PINS)} source digests.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path)
    parser.add_argument("--verify-only", action="store_true")
    args = parser.parse_args()
    prepare(args.checkout.resolve(), args.verify_only)

