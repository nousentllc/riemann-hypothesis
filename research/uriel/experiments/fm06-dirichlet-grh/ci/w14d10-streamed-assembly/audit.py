#!/usr/bin/env python3
"""Audit stock Lean completion against the fixed generated statement and imports."""
import hashlib
import json
import pathlib
import re
import sys

from assemble import probe_text, render, require, selected

ALLOWED = {"Classical.choice", "Quot.sound", "propext"}


def sha(path):
    with path.open("rb") as handle:
        return hashlib.file_digest(handle, "sha256").hexdigest()


def metrics(text):
    def field(name):
        found = re.findall(r"(?m)^\s*" + re.escape(name) + r":\s*(.+)$", text)
        require(len(found) == 1, "missing or repeated resource field " + name)
        return found[0].strip()
    require(field("Exit status") == "0", "nonzero compiler exit")
    return {"wall": field("Elapsed (wall clock) time (h:mm:ss or m:ss)"),
            "max_rss_kib": int(field("Maximum resident set size (kbytes)")),
            "major_page_faults": int(field("Major (requiring I/O) page faults")),
            "minor_page_faults": int(field("Minor (reclaiming a frame) page faults"))}


def audit(out, module):
    probe = module == "OddScaleImports100"
    plan_module = "OddScaleAll10M" if probe else module
    plan = json.loads((out / (plan_module + "-plan.json")).read_text())
    receipt = json.loads((out / "recovery-receipt.json").read_text())
    records = selected(receipt, plan["batches"])
    source, expected_plan = render(records, plan["batches"])
    require(plan == expected_plan, "plan does not match recovery")
    source = probe_text(records) if probe else source
    src = out / (module + ".lean")
    require(src.read_text() == source, "generated source changed")
    require(probe or plan["module"] == module, "unexpected module")
    log = (out / (module + ".log")).read_text()
    require(not re.search(r"(?im)(?:^|\n)[^\n]*\berror(?:\([^\n)]*\))?\s*:", log)
            and "sorryAx" not in log and "PANIC" not in log
            and "declaration uses 'sorry'" not in log, "Lean diagnostic")
    result = metrics((out / (module + "-resource.log")).read_text())
    roots = {}
    if probe:
        for r in records:
            found = re.findall(r"(?m)^" + re.escape(r["root"]) + r"(?:\s|$)", log)
            require(len(found) == 1, "missing or repeated imported declaration " + r["root"])
    else:
        found = re.findall(r"'" + re.escape(plan["root"])
                           + r"' depends on axioms:\s*\[([^\]]*)\]", log)
        require(len(found) == 1, "missing or repeated aggregate axiom list")
        axioms = sorted(x.strip() for x in found[0].split(",") if x.strip())
        require(set(axioms) <= ALLOWED, "unexpected aggregate axiom")
        roots[plan["root"]] = axioms
    binary = out / (module + ".olean")
    require(binary.stat().st_size > 0, "empty compiled module")
    return {"status": "PASS", "stage": "import" if probe else "aggregate",
            "roots": roots, "imported_batch_count": len(records),
            "source_sha256": sha(src), "olean_sha256": sha(binary),
            "recovery_receipt_sha256": sha(out / "recovery-receipt.json"),
            "scope": "stock Lean exact imports" if probe else "stock Lean exact interval theorem",
            **result, **plan}


if __name__ == "__main__":
    print(json.dumps(audit(pathlib.Path(sys.argv[1]), sys.argv[2]), indent=2))
