"""Decode the final theorem from the emitted suffix and resolve its names against the frozen base index."""
import argparse
import hashlib
import json
import re
import subprocess
from pathlib import Path

def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()

def base_names(path, wanted):
    pattern = re.compile(rb'^\{"in":(?:' + b'|'.join(str(i).encode() for i in sorted(wanted)) + rb'),[^\n]+', re.M)
    found = {}
    with subprocess.Popen(["zstd", "-dc", str(path)], stdout=subprocess.PIPE) as proc:
        leftover = b""
        while chunk := proc.stdout.read(4 << 20):
            data = leftover + chunk
            cut = data.rfind(b"\n") + 1
            for match in pattern.finditer(data, 0, cut):
                record = json.loads(match[0])
                found[record["in"]] = record
            leftover = data[cut:]
        if proc.wait() or leftover or found.keys() != wanted:
            raise ValueError("Missing base name or incomplete index")
    return found

def main(a):
    identity = json.loads(a.identity.read_text())
    if sha(a.suffix) != identity["suffix_sha256"] or a.suffix.stat().st_size != identity["suffix_bytes"]:
        raise ValueError("Not the identified suffix")
    expressions, levels, names = {}, {}, {}
    with a.suffix.open("rb") as f:
        for line in f:
            row = json.loads(line)
            if "ie" in row:
                expressions[row.pop("ie")] = row
            elif "il" in row:
                levels[row.pop("il")] = row
            elif "in" in row:
                names[row["in"]] = row
    final = row["thm"]
    wanted = {final["name"]}
    def name(i):
        wanted.add(i)
        return ("name", i)
    def level(i):
        if i == 0:
            return "zero"
        kind, val = next(iter(levels[i].items()))
        if kind == "succ":
            return {kind: level(val)}
        raise ValueError(("unexpected root universe", kind))
    def expr(i):
        kind, v = next(iter(expressions[i].items()))
        if kind == "const":
            obj = {"name": name(v["name"]), "us": [level(u) for u in v["us"]]}
        elif kind == "app":
            obj = {k:expr(v[k]) for k in ("fn","arg")}
        elif kind in ("lam","forallE"):
            obj = {"name":name(v["name"]), "binderInfo":v["binderInfo"],
                   "type":expr(v["type"]), "body":expr(v["body"])}
        elif kind == "bvar":
            obj = v
        else:
            raise ValueError(("unexpected root expression", kind))
        return {kind:obj}
    raw_root = {"type":expr(final["type"]), "value":expr(final["value"])}
    indices = set(wanted)
    while indices:
        missing = indices - names.keys()
        if missing:
            names.update(base_names(a.index, missing))
        indices = {names[i]["str"]["pre"] for i in indices if names[i]["str"]["pre"]}
    def spelling(i):
        parts = []
        while i:
            r = names[i]["str"]
            parts.append(r["str"])
            i = r["pre"]
        return ".".join(reversed(parts))
    def resolve(v):
        if isinstance(v,tuple):
            return spelling(v[1])
        if isinstance(v,dict):
            return {k:resolve(w) for k,w in v.items()}
        if isinstance(v,list):
            return list(map(resolve,v))
        return v
    resolved = resolve(raw_root)
    canonical = json.loads(a.comparison.read_text())["right"]
    if spelling(final["name"])!="FM06.Primality.decidesPrime" or resolved != canonical:
        raise ValueError("Decoded bytes differ from Lean's root")
    result = dict(target=spelling(final["name"]), full_sha256=identity["sha256"],suffix_sha256=identity["suffix_sha256"],
                  base_index_zstd_sha256=sha(a.index), theorem_record=final, identical_to_lean_export=True, resolved=resolved)
    a.output.write_text(json.dumps(result,indent=2)+"\n")
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for n in ("suffix","identity","index","comparison","output"):
        p.add_argument("--"+n,required=True,type=Path)
    main(p.parse_args())
