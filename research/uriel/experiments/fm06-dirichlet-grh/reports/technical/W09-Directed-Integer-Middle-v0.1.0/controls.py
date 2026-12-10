"""Exercise the shipped CLI. A crash for an unrelated reason cannot pass a test."""
import copy
import json
from pathlib import Path
import subprocess
import sys

out = Path(sys.argv[1]).resolve()
out.mkdir(parents=True, exist_ok=True)
raw = Path("cells.json").read_text(encoding="utf8")
cells = json.loads(raw)
count = 0


def reject(name, data, expected):
    global count
    path = out / (name + ".json")
    path.write_text(data, encoding="utf8")
    r = subprocess.run(["node", "directed-middle.mjs", str(path)],
                       capture_output=True, text=True, timeout=20)
    (out / (name + ".log")).write_text(r.stderr, encoding="utf8")
    if r.returncode != 1 or r.stdout or "Error: " + expected not in r.stderr.splitlines():
        raise RuntimeError(f"{name}: expected controlled rejection ({expected})\n{r.stderr}")
    print(f"{name}: rejected ({expected})")
    count += 1


def check(name, expected, change):
    data = copy.deepcopy(cells)
    change(data)
    reject(name, json.dumps(data, indent=2) + "\n", expected)


check("missing-cell", "cell count", lambda x: x.pop(4))
check("gap", "cell adjacency", lambda x: x[3].update(L_lo="19.8"))
check("zero-smoothing", "smoothing", lambda x: x[0].update(a="0"))
check("incorrect-prime-count", "prime-count mismatch 0", lambda x: x[0].update(k=7))
check("extra-decimal", "decimal syntax", lambda x: x[0].update(a="0.46.123"))
check("negative-start", "decimal syntax", lambda x: x[0].update(L_lo="-16.11809565095832"))
check("exponent", "decimal syntax", lambda x: x[0].update(a="46e-2"))
check("trailing-space", "decimal syntax", lambda x: x[0].update(L_hi=x[0]["L_hi"]+" "))
check("trailing-newline", "decimal syntax", lambda x: x[0].update(a="0.46\n"))
check("number-coercion", "decimal syntax", lambda x: x[0].update(a=0.46))
check("null-cell", "cell schema", lambda x: x.__setitem__(0, None))
check("extra-field", "cell schema", lambda x: x[0].update(spare=0))
check("missing-field", "cell schema", lambda x: x[0].pop("a"))
check("prime-count-string", "primorial type", lambda x: x[0].update(k="8"))
check("zero-start", "endpoint order", lambda x: x[0].update(L_lo="0"))
check("reversed", "endpoint order", lambda x: x[0].update(L_hi="16"))
check("equal-endpoints", "endpoint order", lambda x: x[0].update(L_hi=x[0]["L_lo"]))
check("unit-smoothing", "smoothing", lambda x: x[0].update(a="1"))
check("small-x", "x domain", lambda x: x[0].update(L_lo="0.5"))
check("no-left-overlap", "coverage", lambda x: x[0].update(L_lo="16.2"))
check("no-right-overlap", "coverage", lambda x: x[-1].update(L_hi="58"))
check("valid-but-unfrozen", "frozen input digest", lambda x: x[0].update(a="0.461"))
check("different-spelling", "frozen input digest", lambda x: x[0].update(a="0.460"))
reject("duplicate-key", raw.replace('"k": 8', '"k": 7, "k": 8', 1), "frozen input digest")
reject("rounded-k", raw.replace('"k": 8', '"k": 8.00000000000000001', 1), "frozen input digest")
print(f"Rejected {count} malformed or unpinned inputs for the expected reasons.")

phase = subprocess.check_output(["node", "directed-middle.mjs", "cells.json", "--phases"],
                                text=True, timeout=120)
(out / "PHASE-CONTROLS.json").write_text(phase, encoding="utf8")
observed = [(r["cell"], r["p"], r["theta"], r["excess_1e12"]) for r in json.loads(phase)]
expected = [(1, 11, "pi/2", ["261878868144", "261878868145"]),
            (11, 23, "2pi/3", ["1275885989239", "1275885989240"])]
if observed != expected:
    raise ValueError(f"Unexpected directed phase controls {observed}")
print("Both unrestricted phase counterexamples reproduced.")
