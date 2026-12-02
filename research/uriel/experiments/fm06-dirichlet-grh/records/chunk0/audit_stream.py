"""Check named proof bodies and the exact axiom set of an FM-06 export."""

import argparse
from hashlib import sha256
import json
from pathlib import Path


STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def inspect(path, receipt, expected_axioms=STANDARD):
    expected = set(receipt["command"][3:])
    names = {0: ""}
    axioms = set()
    roots = {}
    digest = sha256()
    with path.open("rb") as stream:
        for line in stream:
            digest.update(line)
            if line.startswith(b'{"in":'):
                item = json.loads(line)
                component = item.get("str") or item["num"]
                name = component.get("str", str(component.get("i")))
                parent = names[component["pre"]]
                names[item["in"]] = f"{parent}.{name}" if parent else name
            elif line.startswith(b'{"axiom":'):
                axiom = json.loads(line)["axiom"]
                assert not axiom["isUnsafe"]
                axioms.add(names[axiom["name"]])
            elif line.startswith(b'{"thm":'):
                declaration = json.loads(line)["thm"]
                name = names[declaration["name"]]
                if name in expected:
                    roots[name] = dict(type_id=declaration["type"], proof_id=declaration["value"])
    assert expected == roots.keys(), sorted(expected - roots.keys())
    assert axioms == expected_axioms, sorted(axioms)
    assert digest.hexdigest() == receipt["stream_sha256"]
    assert path.stat().st_size == receipt["stream_bytes"]
    return dict(bytes=path.stat().st_size, sha256=digest.hexdigest(),
                axiom_declarations=sorted(axioms), roots=roots)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stream", type=Path)
    parser.add_argument("receipt", type=Path)
    parser.add_argument("--support-proof", action="append", default=[],
                        help="Require a named supporting proof already present in the stream.")
    args = parser.parse_args()
    receipt = json.loads(args.receipt.read_text())
    receipt["command"].extend(args.support_proof)
    print(json.dumps(inspect(args.stream, receipt), indent=2))
