"""Inspect the first stored proof edges and compare their source-module import closures."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess

from probe_wrapper import BOX, sha


def trace(args):
    reader = Path(__file__).with_name("ReadProofEdges.lean").resolve()
    bins = args.bin.resolve()
    expected = json.loads(Path(__file__).with_name("provider-import-closure.json").read_text())
    edges = dict(map(json.loads, args.headers.open()))
    module = BOX + "MainConclusion"
    def closure(name):
        seen, todo = set(), [name]
        while todo:
            n = todo.pop()
            if n in edges and n not in seen:
                seen.add(n)
                todo.extend(edges[n])
        names = "".join(n + "\n" for n in sorted(seen)).encode()
        return dict(modules=len(seen), module_list_sha256=hashlib.sha256(names).hexdigest())
    roots = ["Main", module, BOX + "ClaimStrip", "Statements", "Supplements.Kernels.MainTheorems", *edges[module]]
    graphs = {n:closure(n) for n in dict.fromkeys(roots) if n in edges}
    assert graphs["Main"]["module_list_sha256"] == expected["roots"]["Main"]["module_list_sha256"]
    supplied = json.loads((args.probe/"probe-result.json").read_text())
    assert module in supplied["restored_inputs"] and supplied["lean_sha256"] == sha(bins/"lean")
    lib = args.probe / "lib/lean"
    root = "LFunction_ne_zero_of_half_lt_re"
    child = "UpperTheory.FinalTheorems.everyCharacter"
    targets = [("Main",root),(module,child),(module,child + "_of_row")]
    evidence = []
    for owner, target in targets:
        obj = (lib / Path(*owner.split("."))).with_suffix(".olean")
        output = subprocess.check_output([bins/"lean","--run",reader,obj,target], text=True,
                                         env=dict(os.environ, LEAN_NUM_THREADS="1"))
        entries = list(map(json.loads, output.splitlines()))
        bodies = [row for row in entries if row["theorem_body"]]
        assert len(bodies) == 1 and bodies[0]["target"] == target
        parts = {s or "public":sha(Path(str(obj) + s)) for s in ("", ".server", ".private")}
        evidence.append(dict(module=owner, archive=supplied["restored_inputs"][owner],
                             object_part_hashes=parts, rows=entries))
    first, second, third = [next(r for r in e["rows"] if r["theorem_body"]) for e in evidence]
    assert first["proof_constants"] == [child]
    assert first["type_constants"] == ["DirichletLNonvanishingRightOfHalf"]
    assert child + "_of_row" in second["proof_constants"] and third["proof_constants"]
    result = dict(provider_revision=expected["provider_revision"], reader_sha256=sha(reader),
                  lean_sha256=sha(bins/"lean"), header_stream_sha256=sha(args.headers),
                  closure_counts=graphs, proof_edges=evidence,
                  scope="Stored proof references and source import closures. No proof was checked by this inspection.")
    args.output.write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("probe","bin","headers","output"):
        p.add_argument("--" + name, type=Path, required=True)
    trace(p.parse_args())
