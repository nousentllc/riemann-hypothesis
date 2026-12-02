"""Elaborate two unchanged provider sources, then compare stored theorem types and proofs."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile
import time
import tomllib

from probe_imports import LEAN, environment
from provider_restore import HEADERS, PARTS, REV, SOURCE, closure, load, sha, write

TARGETS = ("GlobalTheory.LogDerOneProof.logDerOne_holds", "UpperTheory.Lit.linnik")


def measured(cmd, cwd, env, name):
    started = time.monotonic()
    log = cwd / (name + ".stdout")
    err = cwd / (name + ".stderr")
    with log.open("wb") as out, err.open("wb") as errors:
        with subprocess.Popen(cmd, stdout=out, stderr=errors, env=env, cwd=cwd) as p:
            _, status, use = os.wait4(p.pid, 0)
            p.returncode = os.waitstatus_to_exitcode(status)
    receipt = dict(command=[str(v) for v in cmd], exit=p.returncode, stdout_sha256=sha(log),
                   stderr_sha256=sha(err), wall_seconds=round(time.monotonic()-started, 3),
                   child_user_seconds=use.ru_utime, child_system_seconds=use.ru_stime)
    receipt["peak_rss_bytes"] = use.ru_maxrss * (1 if sys.platform == "darwin" else 1024)
    write(cwd/(name+".json"), receipt)
    if p.returncode:
        raise RuntimeError((name, receipt, log.read_text()[:2000], err.read_text()[:2000]))
    return receipt


def main(a):
    w = a.work.resolve()
    source_build = w / a.build
    source_build.mkdir()
    audit = load(w/"owner-audit-500.json")
    assert audit["provider"] == REV and audit["lean_sha256"] == sha(a.bin.resolve()/"lean") == LEAN
    inputs = a.previous.resolve()/"w02-inputs"
    archive = inputs/"provider-source.tar.gz"
    assert sha(archive) == SOURCE
    header = a.previous.resolve()/"w02-graph/import-headers.jsonl"
    assert sha(header) == HEADERS
    graph = dict(map(json.loads, header.open()))
    selector = load(w/"branches-500.json")
    overlay_names = set().union(*(closure(graph, row["owner"]) for row in selector))
    assert len(overlay_names) == 2795
    modules = {n:audit["targets"][n]["owner"] for n in TARGETS}
    sources = {audit["owners"][m]["source"]["path"]:audit["owners"][m]["source"] for m in modules.values()}
    seen = set()
    with tarfile.open(archive,"r|gz") as tar:
        for item in tar:
            path = item.name.removeprefix("riemann-hypothesis-" + REV + "/")
            if path not in sources and path != "lakefile.toml":
                continue
            assert path not in seen and item.isfile()
            data = tar.extractfile(item).read()
            if path in sources:
                identity = sources[path]
                assert hashlib.sha256(data).hexdigest() == identity["sha256"]
                assert hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest() == identity["git_blob"]
            else:
                assert hashlib.sha256(data).hexdigest() == sha(inputs/"lakefile.toml")
            target = source_build/path
            target.parent.mkdir(exist_ok=True, parents=True)
            target.write_bytes(data)
            seen.add(path)
    assert seen == sources.keys() | {"lakefile.toml"}
    project = tomllib.loads((source_build/"lakefile.toml").read_text())
    decl = next(r for r in project["lean_lib"] if r["name"] == "Development")
    assert not decl.get("leanOptions") and project["srcDir"] == "src"
    options = list(project.get("moreLeanArgs", []))
    def lean_options(table, prefix=""):
        for key, value in table.items():
            dotted = prefix + key
            if isinstance(value, dict):
                yield from lean_options(value, dotted+".")
            else:
                yield "-D" + dotted + "=" + (json.dumps(value) if isinstance(value,bool) else str(value))
    options.extend(lean_options(project["leanOptions"]))
    assert "-Dpp.unicode.fun=true" in options
    assert a.bin.resolve().name=="bin"
    env = environment(a,w/"runs/500/lib")
    env["PATH"] = str(a.bin.resolve()) + os.pathsep + env["PATH"]
    compare = Path(__file__).with_name("CompareTheorem.lean").resolve()
    outcomes={}
    for no, (target,module) in enumerate(modules.items(),1):
        owner = audit["owners"][module]
        cached = (w/"runs/500/lib").joinpath(*module.split("."))
        assert all(sha(Path(str(cached)+s)) == owner["restored_parts"][s] for s in PARTS)
        # The file on the command line is the immutable source. Imports use the
        # recorded overlay. Its portion of the owner dependency graph is acyclic.
        imports = {m for m in graph[module] if m in graph}
        deps = set().union(*(closure(graph,m) for m in imports))
        assert module not in deps and deps <= overlay_names
        relative = Path(*module.split(".")); dest = Path("rebuilt")/relative
        (source_build/dest.parent).mkdir(parents=True,exist_ok=True)
        args = ["lean","-j1",*options,"-R",a.module_root,"-o",str(dest)+".olean",owner["source"]["path"]]
        compiled = measured(args, source_build, env, f"build-{no}")
        object_hashes={s:sha(source_build/(str(dest)+s)) for s in PARTS}
        checked = measured(["lean","-j1","--run",compare,str(cached)+".olean",str(dest)+".olean",target],
                           source_build,env,f"compare-{no}")
        # Receipt commands are represented with portable paths; raw output digests are unchanged.
        checked["command"][3]="<replay>/CompareTheorem.lean"
        checked["command"][4]="<overlay>/" + relative.as_posix() + ".olean"
        expr=load(source_build/f"compare-{no}.stdout")
        assert expr["name"] == target and expr["same_name"] and not expr["type_equals_other_proof_control"]
        outcomes[target]=dict(module=module,source=owner["source"],cached_parts=owner["restored_parts"],rebuilt_parts=object_hashes,
                              identical_part={s:h == owner["restored_parts"][s] for s,h in object_hashes.items()},
                              imports_used=len(deps),compiler=compiled,comparison=checked,expressions=expr)
        write(source_build/"progress.json",outcomes)
    write(w/a.output,dict(provider=REV,source_archive_sha256=SOURCE,lean_sha256=LEAN,
          original_lakefile_sha256=sha(source_build/"lakefile.toml"), reader_sha256=sha(compare),
          owner_audit_sha256=sha(w/"owner-audit-500.json"),overlay_size=len(overlay_names),
          overlay_module_list_sha256=hashlib.sha256("".join(n+"\n" for n in sorted(overlay_names)).encode()).hexdigest(),
          module_root=a.module_root, results=outcomes, scope="Two original owner files compiled serially from verbatim pinned source against prebuilt dependencies. Expr.equal compares full named theorem types and proof expressions, including binder annotations and names. This is distinct from independently replaying a transitive proof closure."))
    print(json.dumps({n:r["expressions"] for n,r in outcomes.items()}))


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    for key in ("work","previous","bin","lls"):parser.add_argument("--"+key,type=Path,required=True)
    parser.add_argument("--module-root",choices=("src","."),default="src")
    parser.add_argument("--build",default="source-build-two-exact")
    parser.add_argument("--output",default="source-build-two.json")
    main(parser.parse_args())
