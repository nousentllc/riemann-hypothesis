#!/usr/bin/env python3
"""Audit fresh LLS compatibility first, then the actual seven-target join."""
import argparse
import importlib.util
import json
from pathlib import Path
import re

from recover_accepted import require, sha
from recover_analytic import SOURCE_HASHES

BRIDGE_ROOTS = (
    "FM06.W09.LLSAdapter.llsOutsideOfTheorem11",
    "LLS.Thm11.leastPrimeOutsideSubgroup_of_GRH",
    "FM06.W09.LLSAdapter.llsOutsideOfGRH",
)
NEW_ROOTS = tuple("FM06.WaveB.GRHComposition." + name for name in (
    "globalSharp", "globalSharpEquality", "globalStrict", "weakUniversalIffCoefficient"))
ROOTS = ("FM06.WaveB.finitePremise", "FM06.W09.TailAdapter.tailArithmetic",
         "FM06.W09.LLSAdapter.llsOutsideOfGRH") + NEW_ROOTS


def auditor(accepted):
    spec = importlib.util.spec_from_file_location("accepted_tail_auditor", accepted / "tail/audit_tail.py")
    verifier = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(verifier)
    return verifier


def resource_fields(path):
    text = path.read_text()

    def field(label):
        matches = re.findall(r"(?m)^\s*" + re.escape(label) + r":\s*(.+)$", text)
        require(len(matches) == 1, "resource field " + label)
        return matches[0].strip()

    require(field("Exit status") == "0", "compiler exit")
    return {"wall_time": field("Elapsed (wall clock) time (h:mm:ss or m:ss)"),
            "peak_rss_kib": int(field("Maximum resident set size (kbytes)")),
            "major_page_faults": int(field("Major (requiring I/O) page faults"))}


def gates(accepted, names):
    for name in names:
        require(json.loads((accepted / name).read_text()).get("status") == "PASS", "input gate " + name)


def bridge(receipt, accepted):
    gates(accepted, ("accepted-recovery.json", "analytic-recovery.json",
                     "environment-receipt.json", "foundation-comparison.json"))
    verifier = auditor(accepted)
    roots = verifier.verify_log((receipt / "bridge-kernel.log").read_text(), BRIDGE_ROOTS)
    objects = {}
    for filename, expected in SOURCE_HASHES.items():
        source = receipt / "fresh-bridge" / filename
        require(sha(source) == expected, "fresh bridge source unchanged")
        module = source.stem
        target = source.with_suffix(".olean")
        require(target.is_file() and target.stat().st_size > 0, "fresh bridge compiled output")
        objects[module] = {"source_sha256": expected, "olean_sha256": sha(target),
                           "olean_bytes": target.stat().st_size,
                           **resource_fields(receipt / (module + "-resource.log"))}
    search_path = (receipt / "bridge-lean-path.txt").read_text().strip().split(":")
    forbidden = [accepted / "analytic/build/lib", accepted / "analytic/sources"]
    require(not any(str(path) in search_path for path in forbidden), "archived local analytic objects on search path")
    require(str(accepted / "analytic-upstream") in search_path, "isolated upstream closure on search path")
    return {"status": "PASS", "roots": roots, "objects": objects,
            "scope": "Two unchanged LLS adapters freshly compiled against the pinned fresh FM06 foundation and exact accepted W09 interface. Archived FM06/W09 objects were excluded. GRH remains an explicit theorem argument; no finite proof loaded in this preflight."}


def verify_global_source(text):
    require(re.findall(r"(?m)^import\s+(\w+)$", text)
            == ["W14WaveBFinite", "W09SharpAssembly", "W09LLSFromGRH"], "actual global imports")
    require(re.findall(r"(?m)^theorem\s+(\w+)\b", text)
            == [root.rsplit(".", 1)[1] for root in NEW_ROOTS], "global theorem inventory")
    require(not re.search(r"\b(?:sorry|admit|sorryAx|native_decide)\b", text)
            and not re.search(r"(?m)^\s*(?:axiom|unsafe|opaque|def|lemma)\b", text), "unapproved declaration")
    require(text.count("FM06.WaveB.finitePremise hm (LLSAdapter.llsOutsideOfGRH hGRH)") == 4,
            "all four proofs must use actual finite and precise GRH adapter inputs")
    require("(hf :" not in text and "(hLLS :" not in text and "(hTail :" not in text,
            "unwanted extra explicit premise")
    for short in (root.rsplit(".", 1)[1] for root in NEW_ROOTS):
        for command in ("#check", "#print axioms"):
            require(len(re.findall(r"(?m)^" + re.escape(command) + r"\s+" + re.escape(short) + r"\s*$", text)) == 1,
                    "global root readback " + short)


def verify_remaining_types(text):
    for root in NEW_ROOTS:
        match = re.search(r"(?ms)^" + re.escape(root) + r"(?=\s|:)(.*?)\n'" + re.escape(root) + r"'", text)
        require(match is not None, "global type block " + root)
        block = match[1]
        require("FM06.W09.Global.MiddlePremises" in block
                and "Erdos985.DirichletLNonvanishingRightOfHalf" in block, "exact analytic parameters " + root)
        require(not any(value in block for value in ("FinitePremise", "LLSOutside", "TailArithmetic")),
                "extra interface parameter in global type " + root)


def global_join(receipt, accepted):
    gates(accepted, ("accepted-recovery.json", "analytic-recovery.json", "environment-receipt.json",
                     "foundation-comparison.json", "production-match.json"))
    require(json.loads((receipt / "bridge-verdict.json").read_text())["status"] == "PASS", "fresh bridge preflight")
    source = receipt / "W14WaveBGRHGlobal.lean"
    verify_global_source(source.read_text())
    text = (receipt / "kernel.log").read_text()
    roots = auditor(accepted).verify_log(text, ROOTS)
    verify_remaining_types(text)
    binary = receipt / "W14WaveBGRHGlobal.olean"
    require(binary.is_file() and binary.stat().st_size > 0, "actual global compiled output")
    return {"status": "PASS", "roots": roots, "new_global_roots": list(NEW_ROOTS),
            "remaining_premises": ["FM06.W09.Global.MiddlePremises",
                                   "Erdos985.DirichletLNonvanishingRightOfHalf"],
            "source_sha256": sha(source), "olean_sha256": sha(binary), "olean_bytes": binary.stat().st_size,
            **resource_fields(receipt / "W14WaveBGRHGlobal-resource.log"),
            "fresh_bridge_receipt_sha256": sha(receipt / "bridge-verdict.json"),
            "scope": "Actual accepted full100 finite and tail proof objects joined with the freshly compiled precise GRH-to-LLS bridge in one Lean environment. The middle exclusions and external GRH proposition remain explicit. Kernel compilation/axiom audit only; no independent global replay claimed."}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("bridge", "global"))
    parser.add_argument("receipt", type=Path)
    parser.add_argument("accepted", type=Path)
    args = parser.parse_args()
    function = bridge if args.mode == "bridge" else global_join
    print(json.dumps(function(args.receipt, args.accepted), indent=2))


if __name__ == "__main__":
    main()
