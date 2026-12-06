"""Execute the unchanged Python adapter against independently evaluated Lean definitions."""
import hashlib
import importlib.util
import json
import math
import os
import subprocess
from collections import Counter
from pathlib import Path

from check_export import ENV, LEAN_BIN, WORK, digest, measure, OUT, record

BASE = WORK.parent / "FM06_Publication_2026-12-01/research/uriel/experiments/fm06-dirichlet-grh/records/baseline/scripts/miller_adapter.py"
ADAPTER = Path(os.environ.get("FM06_ADAPTER", BASE))


def main():
    spec = importlib.util.spec_from_file_location("fm06_adapter", ADAPTER)
    adapter = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(adapter)
    measure("comparison", [LEAN_BIN/"lean", "-j1", "--run", "Compare.lean"])
    rows = (OUT/"comparison.stdout").read_text().splitlines()
    outcomes = Counter()
    seen = {}
    for row in rows:
        ns, aa, lhs, rhs = row.split(",")
        n, a = int(ns), int(aa)
        if (n,a) in seen or not 1 <= a < n or n<3 or n%2==0 or lhs not in ("true","false"):
            raise ValueError(row)
        actual = adapter.strong_probable_prime(n,a)
        if lhs!=rhs or actual!=(lhs=="true"):
            raise ValueError(row)
        seen[n,a]=actual
        cat = "nonunit" if math.gcd(a,n)>1 else ("unit_accepted" if actual else "unit_rejected")
        outcomes[cat] += 1
    extras=[341,561,1105,1729,2047,3277,4033,65537,3215031751]
    expected={(n,a) for n in range(3,256,2) for a in range(1,n)}
    expected.update((n,a) for n in extras for a in (1,2,3,5,7,11,n-1))
    if set(seen)!=expected:
        raise ValueError("Corpus coverage differs")
    # The final square is essential at (5,2); gcd rejection is exercised at (9,3);
    # the composite 2047 distinguishes a strong probable prime to one base from a prime.
    controls={(5,2):True,(9,3):False,(2047,2):True,(2047,3):False,(9,1):True,(9,8):True}
    if any(seen[k]!=v for k,v in controls.items()):
        raise ValueError("Named control failed")
    invalid=[(1,1),(2,1),(10,3),(9,0),(9,9)]
    for n,a in invalid:
        try: adapter.strong_probable_prime(n,a)
        except ValueError: continue
        raise ValueError("Invalid-domain control accepted")
    record("comparison-summary",dict(adapter_sha256=digest(ADAPTER),corpus_sha256=digest(OUT/"comparison.stdout"),
        admitted_pairs=len(expected),dense_pairs=sum(range(2,255,2)),additional_pairs=len(extras)*7,
        categories=dict(outcomes),mismatches=0,invalid_domain_controls=invalid,
        named_controls=[{"n":n,"a":a,"accepted":v} for (n,a),v in controls.items()]))


if __name__=="__main__":
    main()
