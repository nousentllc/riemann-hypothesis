import hashlib
import json
from pathlib import Path
import re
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


p = Path(sys.argv[1])
require(len(sys.argv) == 2, "invalid audit mode")
names = json.loads((p / "roots.json").read_text())
require(isinstance(names, list) and all(isinstance(n, str) for n in names)
        and len(names) == len(set(names)) == 37, "invalid root inventory")
roots, hashes = audit(p, names, "W09UniformTail.lean", "FM06.W09.UniformTail.",
                      ["W09Elementary.lean", "W09UniformTail.lean"])
print(json.dumps({
    "status": "PASS", "roots": roots, "source_sha256s": hashes,
    "scope": "Uniform exact comparison of the LLS numerical bound for every log q≥58. LLS Theorem 1.1(1) and GRH are not proved."
}, indent=2))
