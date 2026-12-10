import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def lean_code(text):
    """Drop nested Lean block comments, line comments and quoted strings."""
    out = []
    i = depth = 0
    quoted = False
    while i < len(text):
        if depth:
            if text.startswith("/-", i):
                depth += 1
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                if text[i] == "\n":
                    out.append("\n")
                i += 1
        elif quoted:
            if text[i] == "\\":
                i += 2
            elif text[i] == '"':
                quoted = False
                i += 1
            else:
                if text[i] == "\n":
                    out.append("\n")
                i += 1
        elif text.startswith("/-", i):
            out.append(" ")
            depth = 1
            i += 2
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end == -1 else end
        elif text[i] == '"':
            out.append(" ")
            quoted = True
            i += 1
        else:
            out.append(text[i])
            i += 1
    require(depth == 0 and not quoted, "unterminated source comment or string")
    return "".join(out)


def audit(p, names, source, namespace, dependencies):
    log = (p / "kernel.log").read_text()
    require(not re.search(r"\berror(?:\([^\r\n)]*\))?\s*:", log), "Lean diagnostic")
    require("sorryAx" not in log, "sorryAx in log")
    source_hashes = {}
    for filename in dependencies:
        raw = (p / filename).read_bytes()
        code = lean_code(raw.decode("utf8"))
        require(not re.search(r"\b(?:unsafe|axiom|sorry|admit)\b", code), "unapproved source token in " + filename)
        source_hashes[filename] = hashlib.sha256(raw).hexdigest()
    decls = re.findall(r"^#print axioms ([a-zA-Z0-9_]+)$", (p / source).read_text(), re.M)
    require(decls == names, "printed target inventory differs")
    roots = {}
    for n in names:
        key = namespace + n
        pat = r"^'" + re.escape(key) + r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$"
        matches = re.findall(pat, log, re.M)
        require(len(matches) == 1, "missing or duplicate target " + key)
        axioms = {t.strip() for t in matches[0].split(",") if t.strip()}
        require(axioms <= {"propext", "Classical.choice", "Quot.sound"}, "unexpected axiom for " + key)
        roots[key] = sorted(axioms)
    return roots, source_hashes


def main():
    require(len(sys.argv) == 3 and sys.argv[2] in ("preflight", "full"), "audit arguments")
    p = Path(sys.argv[1])
    mode = sys.argv[2]
    modules = [("W14WaveBAdapter", ["finitePremiseFromOdd", "globalSharpFromOdd"])]
    if mode == "full":
        modules.append(("W14WaveBFinite", ["oddPremise", "finitePremise", "globalSharpFromFinite"]))
    results = {}
    sources = {}
    compiled = {}
    for module, names in modules:
        stage = p / module
        dependencies = ["W09Elementary.lean", "W09CoefficientLower.lean",
                        "W09GlobalEnvelope.lean", "FiniteSharpFromOdd.lean",
                        "W14WaveBAdapter.lean"]
        if mode == "full":
            dependencies.append("W14WaveBFinite.lean")
        roots, hashes = audit(stage, names, module + ".lean", "FM06.WaveB.", dependencies)
        results.update(roots)
        for filename, digest in hashes.items():
            require(filename not in sources or sources[filename] == digest,
                    "source differs between audited stages " + filename)
        sources.update(hashes)
        binary = p / (module + ".olean")
        require(binary.is_file() and binary.stat().st_size > 0, "compiled module absent")
        resource = (p / (module + "-resource.log")).read_text()
        def resource_field(pattern, name):
            values = re.findall(pattern, resource, re.M)
            require(len(values) == 1, "resource field " + name)
            return values[0]
        exit_code = int(resource_field(r"^\s*Exit status:\s*(\d+)\s*$", "exit"))
        require(exit_code == 0, "compiler resource exit")
        compiled[module] = {
            "sha256": hashlib.sha256(binary.read_bytes()).hexdigest(),
            "bytes": binary.stat().st_size,
            "exit_code": exit_code,
            "peak_rss_kib": int(resource_field(r"^\s*Maximum resident set size \(kbytes\):\s*(\d+)\s*$", "rss")),
            "wall_time": resource_field(r"^\s*Elapsed \(wall clock\) time \(h:mm:ss or m:ss\):\s*(\S+)\s*$", "wall"),
            "resource_sha256": hashlib.sha256(resource.encode()).hexdigest(),
        }
    control = Path(__file__).resolve().parent
    repository = Path(subprocess.check_output(["git", "-C", str(control), "rev-parse", "--show-toplevel"], text=True).strip())
    commit = subprocess.check_output(["git", "-C", str(repository), "rev-parse", "HEAD"], text=True).strip()
    require(re.fullmatch(r"[0-9a-f]{40}", commit) is not None and commit == os.environ["GITHUB_SHA"],
            "checked-out source commit")
    paths = {
        "W14WaveBAdapter.lean": control / "W14WaveBAdapter.lean",
        "W09Elementary.lean": control.parent / "w09-analytic-bridge/W09Elementary.lean",
        "W09CoefficientLower.lean": control.parent / "w09-global-envelope/W09CoefficientLower.lean",
        "W09GlobalEnvelope.lean": control.parent / "w09-global-envelope/W09GlobalEnvelope.lean",
    }
    if mode == "full":
        paths["W14WaveBFinite.lean"] = control / "W14WaveBFinite.lean"
    for filename, path in paths.items():
        relative = path.relative_to(repository).as_posix()
        committed = subprocess.check_output(["git", "-C", str(repository), "show", commit + ":" + relative])
        require(hashlib.sha256(committed).hexdigest() == sources[filename],
                "source differs from checked-out commit " + filename)
    require(sources["FiniteSharpFromOdd.lean"] == "25ccd0a0c98b888ed2184b8c4632462ea5226686fa75423c2c96ce3c00743285",
            "accepted finite implication source")
    print(json.dumps({
        "status": "PASS", "mode": mode, "roots": results, "source_sha256s": sources,
        "source_commit": commit, "compiled_modules": compiled,
        "scope": (
            "The finite implication interface compiles with OddPremise explicit."
            if mode == "preflight" else
            "The complete 100-batch theorem supplies OddPremise and FinitePremise. "
            "MiddlePremises, LLSOutside and TailArithmetic remain explicit."
        )
    }, indent=2))


if __name__ == "__main__":
    main()

