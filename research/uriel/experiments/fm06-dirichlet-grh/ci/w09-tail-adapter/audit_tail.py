"""Audit tail/ sharpness Lean receipts; derived from Wave C's accepted auditor.

This checks terminal logs, the fixed target inventory, local source declarations,
and the presence of compiled artifacts. It is not an independent proof replay.
"""
import argparse
import hashlib
import json
import re
from pathlib import Path

MODULE_ROOTS = {
    "W09TailAdapter": (
        "FM06.W09.TailAdapter.tailArithmetic",
        "FM06.W09.TailAdapter.tailSharp",
        "FM06.W09.TailAdapter.globalSharp",
    ),
    "W09SharpAssembly": (
        "FM06.W09.SharpAssembly.sharpWitnessEquality",
        "FM06.W09.SharpAssembly.globalSharpEquality",
        "FM06.W09.SharpAssembly.globalStrict",
        "FM06.W09.SharpAssembly.weakUniversalIffCoefficient",
        "FM06.W09.SharpAssembly.noStrictAtThree",
    ),
}
ALL_ROOTS = tuple(root for roots in MODULE_ROOTS.values() for root in roots)
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
ERROR_DIAGNOSTIC = re.compile(
    r"(?im)(?:^|[\s:])error(?:\s*(?:\[[^\]\r\n]*\]|\([^\)\r\n]*\)))?\s*:"
)
ADMITTED_DIAGNOSTIC = re.compile(
    r"\bsorryAx\b|\bdeclaration\s+uses\s+[\x27\x22`]?sorry\b|\badmitted\s+proof\b",
    re.I,
)
WARNING_DIAGNOSTIC = re.compile(
    r"(?i)(?:^|[\s:])warning(?:\s*(?:\[[^\]]*\]|\([^\)]*\)))?\s*:"
)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def verify_inventory(roots):
    require(tuple(roots) == ALL_ROOTS, "target inventory does not match the eight fixed roots")


def verify_source(text, roots):
    short = [root.rsplit(".", 1)[1] for root in roots]
    declarations = re.findall(r"(?m)^theorem\s+(\w+)\b", text)
    require(declarations == short, "source theorem inventory mismatch")
    require(not re.search(r"\b(?:sorry|admit|sorryAx|native_decide)\b", text),
            "forbidden proof placeholder or native proof shortcut in source")
    require(not re.search(r"(?m)^\s*(?:axiom|opaque|unsafe|def|lemma)\b", text),
            "unexpected declaration form in source")
    for name in short:
        for command in ("#check", "#print axioms"):
            matches = re.findall(r"(?m)^" + re.escape(command) + r"\s+" + re.escape(name) + r"\s*$", text)
            require(len(matches) == 1, "missing or duplicate source command " + command + " " + name)


def verify_log(text, roots):
    require(len(roots) == len(set(roots)) > 0, "nonempty unique roots required")
    require(not ERROR_DIAGNOSTIC.search(text), "Lean error diagnostic")
    require(not ADMITTED_DIAGNOSTIC.search(text), "admitted proof diagnostic")
    result = {}
    for root in roots:
        matches = re.findall(
            r"'" + re.escape(root) + r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
            text,
        )
        require(len(matches) == 1, "missing or duplicate axiom target " + root)
        axioms = {value.strip() for value in matches[0].split(",") if value.strip()}
        require(axioms <= ALLOWED_AXIOMS, "unexpected axioms " + root)
        short = root.rsplit(".", 1)[1]
        checks = re.findall(
            r"(?m)^(?:" + re.escape(root) + "|" + re.escape(short) + r")(?:\s*:|\s+\()",
            text,
        )
        require(len(checks) == 1, "missing or duplicate type target " + root)
        result[root] = sorted(axioms)
    return result


def audit(directory, tail_only=False):
    directory = Path(directory)
    verify_inventory((directory / "targets.txt").read_text().splitlines())
    modules = ("W09TailAdapter",) if tail_only else tuple(MODULE_ROOTS)
    roots = tuple(root for module in modules for root in MODULE_ROOTS[module])
    source_hashes = {}
    for module in modules:
        source = directory / (module + ".lean")
        verify_source(source.read_text(), MODULE_ROOTS[module])
        source_hashes[source.name] = hashlib.sha256(source.read_bytes()).hexdigest()
        compiled = directory / (module + ".olean")
        require(compiled.is_file() and compiled.stat().st_size > 0,
                "missing compiled file " + compiled.name)
    text = (directory / "kernel.log").read_text()
    result = verify_log(text, roots)
    return {
        "status": "PASS",
        "mode": "tail-only" if tail_only else "tail-and-sharpness",
        "roots": result,
        "informational_warnings": [line for line in text.splitlines() if WARNING_DIAGNOSTIC.search(line)],
        "source_sha256": source_hashes,
        "scope": "TailArithmetic is supplied by the uniform arithmetic proof. Global results remain conditional on FinitePremise, MiddlePremises, and LLSOutside. This receipt is a Lean compilation/axiom audit, not independent replay.",
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("directory", type=Path)
    parser.add_argument("--tail-only", action="store_true")
    args = parser.parse_args()
    print(json.dumps(audit(args.directory, args.tail_only), indent=2))


if __name__ == "__main__":
    main()
