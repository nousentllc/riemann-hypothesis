"""Locate a syntactic difference in each rebuilt proof and compare constant references."""
import argparse
import os
from pathlib import Path

from probe_imports import LEAN
from provider_restore import load, sha, write
from rebuild_two_owners import measured


def compare(work, bins, build, previous, output):
    build = work / build
    old = work / previous
    control = load(old)
    lean = bins.resolve() / "lean"
    assert sha(lean) == control["lean_sha256"] == LEAN
    reader = Path(__file__).with_name("CompareProofShapes.lean").resolve()
    env = dict(os.environ, PATH=str(lean.parent) + os.pathsep + os.environ["PATH"], LEAN_NUM_THREADS="1")
    evidence = {}
    for i, (name, earlier) in enumerate(control["results"].items(), 1):
        relative = Path(*earlier["module"].split("."))
        cached = work/"runs/500/lib"/relative
        fresh = build/"rebuilt"/relative
        for prefix, key in ((cached, "cached_parts"), (fresh, "rebuilt_parts")):
            assert all(sha(Path(str(prefix)+suffix)) == digest for suffix,digest in earlier[key].items())
        args = ["lean", "-j1", "--run", reader, str(cached)+".olean", str(fresh)+".olean", name]
        row = measured(args, build, env, f"shape-{i}")
        row["command"][3:6] = ["<replay>/CompareProofShapes.lean", "<overlay>/"+relative.as_posix()+".olean",
                               "rebuilt/" + relative.as_posix() + ".olean"]
        evidence[name] = dict(command=row, observation=load(build/f"shape-{i}.stdout"))
        obs = evidence[name]["observation"]
        assert obs["name"] == name and obs["self_controls_no_divergence"]
        assert (obs["first_non_alpha_divergence"] is None) == earlier["expressions"]["proof_alpha_equivalent"]
    write(work/output, dict(source_build_receipt_sha256=sha(old), reader_sha256=sha(reader), lean_sha256=LEAN,
        results=evidence, scope="Calls Lean Expr.eqv on stored proof values, descending a fixed child order to localize one syntactic difference and enumerating named constants. This locates a difference without establishing its origin or logical significance."))
    print("Compared", len(evidence), "pairs")


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for k in ("work", "bin"): p.add_argument("--"+k,type=Path,required=True)
    p.add_argument("--build",default="source-build-two-exact")
    p.add_argument("--previous",default="source-build-two.json")
    p.add_argument("--output",default="source-build-two-differences.json")
    a=p.parse_args(); compare(a.work.resolve(),a.bin,a.build,a.previous,a.output)
