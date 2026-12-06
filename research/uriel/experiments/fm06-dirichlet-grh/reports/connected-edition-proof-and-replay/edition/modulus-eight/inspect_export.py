"""Inventory the three requested proof bodies and axiom declarations in a modulus-eight export."""
import hashlib
import json
import sys
from pathlib import Path

ROOTS = ["W03Block8.block8", "W03Block8.interval_sound", "W03Block8.generated_by_api_witness"]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def scan(path):
    digest = hashlib.sha256()
    names = {0: ""}
    found = {}
    axioms = []
    with path.open("rb") as stream:
        for line in stream:
            digest.update(line)
            record = json.loads(line)
            if "in" in record:
                part = record["str"] if "str" in record else record["num"]
                tail = part["str"] if "str" in record else str(part["i"])
                prefix = names[part["pre"]]
                names[record["in"]] = (prefix + "." if prefix else "") + tail
            if "thm" in record:
                decl = record["thm"]
                name = names[decl["name"]]
                if name in ROOTS:
                    if name in found:
                        raise ValueError(f"Repeated proof body for {name}")
                    found[name] = {"type_id": decl["type"], "proof_id": decl["value"]}
            if "axiom" in record:
                axioms.append(names[record["axiom"]["name"]])
    if set(found) != set(ROOTS) or set(axioms) != AXIOMS:
        raise ValueError(f"Unexpected roots or axiom inventory: {found}, {axioms}")
    return dict(bytes=path.stat().st_size, sha256=digest.hexdigest(), requested_roots=ROOTS,
                root_records=found, stream_axioms=sorted(axioms))


if __name__ == "__main__":
    print(json.dumps(scan(Path(sys.argv[1])), indent=2))

