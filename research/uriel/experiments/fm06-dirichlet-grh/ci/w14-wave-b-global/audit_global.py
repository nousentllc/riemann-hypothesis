#!/usr/bin/env python3
"""Audit the one compiled composition against actual recovered proof inputs."""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import re

NEW_ROOTS = tuple("FM06.WaveB.FullComposition." + name for name in (
    "globalSharp", "globalSharpEquality", "globalStrict", "weakUniversalIffCoefficient"))
ROOTS = ("FM06.WaveB.finitePremise", "FM06.W09.TailAdapter.tailArithmetic") + NEW_ROOTS


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def sha(path):
    with path.open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def audit(receipt, accepted):
    for name in ("accepted-recovery.json", "environment-receipt.json", "production-match.json"):
        require(json.loads((accepted / name).read_text())["status"] == "PASS", "input gate " + name)
    spec = importlib.util.spec_from_file_location("accepted_tail_auditor", accepted / "tail/audit_tail.py")
    verifier = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(verifier)
    source = receipt / "W14WaveBGlobal.lean"
    text = source.read_text()
    declarations = re.findall(r"(?m)^theorem\s+(\w+)\b", text)
    require(declarations == [root.rsplit(".", 1)[1] for root in NEW_ROOTS], "new root inventory")
    require(not re.search(r"\b(?:sorry|admit|sorryAx|native_decide)\b", text)
            and not re.search(r"(?m)^\s*(?:axiom|unsafe|opaque|def|lemma)\b", text), "unapproved source")
    require(re.findall(r"(?m)^import\s+(\w+)$", text) == ["W14WaveBFinite", "W09SharpAssembly"], "actual import roots")
    roots = verifier.verify_log((receipt / "kernel.log").read_text(), ROOTS)
    resource = (receipt / "W14WaveBGlobal-resource.log").read_text()
    def field(label):
        values = re.findall(r"(?m)^\s*" + re.escape(label) + r":\s*(.+)$", resource)
        require(len(values) == 1, "resource field " + label)
        return values[0].strip()
    require(field("Exit status") == "0", "compiler exit")
    binary = receipt / "W14WaveBGlobal.olean"
    require(binary.is_file() and binary.stat().st_size > 0, "compiled output")
    return {
        "status": "PASS", "roots": roots, "new_global_roots": list(NEW_ROOTS),
        "remaining_premises": ["FM06.W09.Global.MiddlePremises", "FM06.W09.Global.LLSOutside"],
        "source_sha256": sha(source), "olean_sha256": sha(binary), "olean_bytes": binary.stat().st_size,
        "peak_rss_kib": int(field("Maximum resident set size (kbytes)")),
        "wall_time": field("Elapsed (wall clock) time (h:mm:ss or m:ss)"),
        "major_page_faults": int(field("Major (requiring I/O) page faults")),
        "scope": "Actual accepted finite and tail proof objects composed in one Lean environment. This is kernel compilation and axiom audit; independent replay remains separate.",
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("receipt", type=Path)
    parser.add_argument("accepted", type=Path)
    args = parser.parse_args()
    print(json.dumps(audit(args.receipt, args.accepted), indent=2))


if __name__ == "__main__":
    main()
