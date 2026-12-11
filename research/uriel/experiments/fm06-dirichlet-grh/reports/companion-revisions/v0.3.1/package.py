"""Recreate the two editable, standalone source-and-evidence archives from the checked baseline."""
import argparse
import hashlib
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parent
PIN = "08ce9b912b3aad5d564f9f4a58402a3ead152e1c491ae3b40c03de551b3d3e02"
NAMES = {"w14": "FM06_W14_Enumeration_to_Certification_v0.3.1",
         "w0810": "FM06_W08_W10_Beyond_Random_Generation_v0.3.1"}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def include_prior(paper, path):
    if path.parts[0] in {"checks", "evidence", "historical"}:
        return True
    if paper == "w0810" and path.parts[0] == "verification" and len(path.parts) > 1:
        if path.parts[1] == "build":
            return False
        if path.parts[1] == "replay-2026-12-10":
            return len(path.parts) == 3 or path.parts[2] == "small"
        return True
    return False


def write_member(archive, name, data):
    info = ZipInfo(name, (2026, 12, 10, 0, 0, 0))
    info.create_system = 3
    info.external_attr = 0o100644 << 16
    archive.writestr(info, data, compress_type=ZIP_DEFLATED, compresslevel=9)


def package(baseline, out):
    manifest = (baseline / "SHA256SUMS").read_bytes()
    if digest(manifest) != PIN:
        raise ValueError("Wrong baseline manifest")
    frozen = {name: sha for sha, name in (row.split("  ", 1) for row in manifest.decode().splitlines())}
    out.mkdir(parents=True, exist_ok=True)
    for key, name in NAMES.items():
        payload = {}
        prefix = key + "/"
        for member, expected in frozen.items():
            if member.startswith(prefix):
                rel = Path(member[len(prefix):])
                if include_prior(key, rel):
                    data = (baseline / member).read_bytes()
                    if digest(data) != expected:
                        raise ValueError("Frozen input changed: " + member)
                    payload[rel.as_posix()] = data
        for path in sorted((ROOT / key).rglob("*")):
            if not path.is_file() or path.parent == ROOT / key and path.suffix == ".pdf":
                continue
            rel = path.relative_to(ROOT / key).as_posix()
            if rel in payload:
                raise ValueError("Candidate overwrote frozen evidence: " + rel)
            payload[rel] = path.read_bytes()
        payload["SHA256SUMS"] = "".join(f"{digest(data)}  {p}\n" for p, data in sorted(payload.items())).encode()
        target = out / (name + "_Source_and_Evidence.zip")
        with ZipFile(target, "w") as archive:
            for path, data in sorted(payload.items()):
                write_member(archive, name + "/" + path, data)
        print(target.name, len(payload)-1, digest(target.read_bytes()))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    package(args.baseline, args.output)
