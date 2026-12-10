#!/usr/bin/env python3
"""Stream-inspect Lean 4.35 NDJSON: proof-bearing roots and axiom inventory.
This is an inventory check, not a proof checker."""
import hashlib
import json
import sys
from pathlib import Path

stream, rootfile, output = map(Path, sys.argv[1:4])
expected = set(rootfile.read_text().splitlines())
raw = rootfile.read_text().splitlines()
if not expected or len(expected) != len(raw) or "" in expected:
    raise ValueError("empty or duplicate root inventory")
allowed = {"propext", "Classical.choice", "Quot.sound"}
names = {0: ""}
roots, axioms = {}, set()
sha = hashlib.sha256()
size = records = 0
with stream.open("rb") as f:
    for line in f:
        sha.update(line)
        size += len(line)
        records += 1
        obj = json.loads(line)
        if "in" in obj:
            item = obj.get("str", obj.get("num"))
            if item is None:
                raise ValueError("unknown name record")
            part = str(item.get("str", item.get("i")))
            pre = names[item["pre"]]
            names[obj["in"]] = pre + "." + part if pre else part
        for kind in ("thm", "def", "opaque", "axiom"):
            if kind not in obj:
                continue
            item = obj[kind]
            name = names[item["name"]]
            if kind == "axiom":
                axioms.add(name)
            if name in expected:
                if name in roots or kind == "axiom" or "value" not in item:
                    raise ValueError(f"invalid root record: {name}")
                roots[name] = {"kind": kind, "type_id": item["type"], "proof_or_value_id": item["value"]}
if roots.keys() != expected:
    raise ValueError(f"missing roots: {expected - roots.keys()}")
if not axioms <= allowed:
    raise ValueError(f"unexpected axioms: {axioms - allowed}")
result = {"sha256": sha.hexdigest(), "bytes": size, "records": records,
          "axiom_declarations": sorted(axioms), "roots": roots}
output.write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps(result, indent=2))
