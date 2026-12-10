"""Check the six analytic-bridge/arithmetic receipts; not independent replay."""
import argparse
import hashlib
import json
import re
from pathlib import Path

MODULE_ROOTS = {
    "W09ConductorSaving": (
        "FM06.W09.MiddleArithmetic.conductorLogBudget",
        "FM06.W09.MiddleArithmetic.conductorSaving",
        "FM06.W09.MiddleArithmetic.obstructionCostLogBudget",
    ),
    "W09LLSStatementAdapter": (
        "FM06.W09.LLSAdapter.llsOutsideOfTheorem11",
    ),
    "W09LLSFromGRH": (
        "FM06.W09.LLSAdapter.llsOutsideOfGRH",
    ),
}
ROOTS = (MODULE_ROOTS["W09ConductorSaving"] + MODULE_ROOTS["W09LLSStatementAdapter"]
         + ("LLS.Thm11.leastPrimeOutsideSubgroup_of_GRH",)
         + MODULE_ROOTS["W09LLSFromGRH"])
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
ERROR = re.compile(r"(?im)(?:^|[\s:])error(?:\s*(?:\[[^\]\r\n]*\]|\([^\)\r\n]*\)))?\s*:")
ADMITTED = re.compile(r"\bsorryAx\b|\bdeclaration\s+uses\s+['\"\x60]?sorry\b|\badmitted\s+proof\b", re.I)
WARNING = re.compile(r"(?im)(?:^|[\s:])warning(?:\s*(?:\[[^\]\r\n]*\]|\([^\)\r\n]*\)))?\s*:")

def require(ok, msg):
    if not ok:
        raise ValueError(msg)

def verify_source(text, roots):
    names = [r.rsplit(".", 1)[1] for r in roots]
    require(re.findall(r"(?m)^theorem\s+(\w+)\b", text) == names, "source theorem inventory")
    require(not re.search(r"\b(?:sorry|admit|sorryAx|native_decide)\b", text), "forbidden source proof form")
    require(not re.search(r"(?m)^\s*(?:axiom|opaque|unsafe|def|lemma)\b", text), "unexpected source declaration")
    for r in roots:
        for cmd in ("#check", "#print axioms"):
            require(len(re.findall(r"(?m)^" + re.escape(cmd) + r"\s+" + re.escape(r) + r"\s*$", text)) == 1,
                    "missing or repeated source command: " + r)

def verify_log(text, roots=ROOTS):
    require(not ERROR.search(text), "Lean error diagnostic")
    require(not ADMITTED.search(text), "admitted proof diagnostic")
    result = {}
    for r in roots:
        matches = re.findall(r"'" + re.escape(r) + r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", text)
        require(len(matches) == 1, "missing or duplicate axiom record: " + r)
        axioms = {x.strip() for x in matches[0].split(",") if x.strip()}
        require(axioms <= ALLOWED, "unexpected axioms: " + r)
        short = r.rsplit(".", 1)[1]
        require(len(re.findall(r"(?m)^(?:" + re.escape(r) + "|" + re.escape(short) + r")(?:\s*:|\s+(?:\(|\{|\[))", text)) == 1,
                "missing or duplicate type record: " + r)
        result[r] = sorted(axioms)
    return result

def audit(directory, conductor_only=False):
    directory = Path(directory)
    require((directory / "targets.txt").read_text().splitlines() == list(ROOTS), "fixed target inventory")
    if not conductor_only:
        summary = json.loads((directory / "build/summary.json").read_text())
        require(summary.get("root") == "W09AnalyticAudit", "wrong compilation root")
        require(not summary.get("failed") and not summary.get("pending"), "incomplete source build")
        require("W09AnalyticAudit" in summary.get("accepted", []), "audit module did not compile")
    modules = ("W09ConductorSaving",) if conductor_only else tuple(MODULE_ROOTS)
    roots = MODULE_ROOTS["W09ConductorSaving"] if conductor_only else ROOTS
    hashes = {}
    for module in modules:
        source = directory / (module + ".lean")
        verify_source(source.read_text(), MODULE_ROOTS[module])
        compiled = directory / (module + ".olean")
        require(compiled.is_file() and compiled.stat().st_size > 0, "missing compiled module: " + module)
        hashes[source.name] = hashlib.sha256(source.read_bytes()).hexdigest()
    log = (directory / "kernel.log").read_text()
    return {
        "status": "PASS",
        "mode": "conductor-only" if conductor_only else "lls-and-conductor",
        "roots": verify_log(log, roots),
        "source_sha256": hashes,
        "informational_warnings": [l for l in log.splitlines() if WARNING.search(l)],
        "scope": ("Three elementary conductor/log-budget lemmas. No LLS implication or middle-cell exclusion is established by this mode. No independent replay is claimed." if conductor_only else "Three elementary conductor/log-budget lemmas, the exact upstream LLS Theorem1.1(1), and its representation and GRH adapters. LLSOutside is supplied conditional on Erdos985.DirichletLNonvanishingRightOfHalf. No GRH provider is imported, MiddlePremises remains open, and no independent proof-export replay is claimed."),
    }

if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("directory", type=Path)
    p.add_argument("--conductor-only", action="store_true")
    args = p.parse_args()
    print(json.dumps(audit(args.directory, args.conductor_only), indent=2))
