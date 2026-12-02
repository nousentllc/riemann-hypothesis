"""Bind a stored declaration-reference path, an owner object, and its pinned source.

Run with the exact source tar, local Git tree, signed-off cache manifest, restored
objects, and pinned Lean binary. No network is used. Output is a provenance
check. Kernel verdicts and extensional interpretations are separate evidence.
"""
import argparse
from collections import Counter, defaultdict
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tarfile
from tempfile import TemporaryDirectory

from provider_restore import FIRST, HEADERS, LEANTAR, MANIFEST, PARTS, REV, SOURCE, closure, load, manifest, sha, write
from probe_imports import LEAN

EXAMPLES = {
    "GlobalTheory.LogDerOneProof.logDerOne_holds": ("Development.AbelianVarietyTheory.PublishedTheorems.AutomorphicForms₂.LogDerOne", "LogDerOne"),
    "UpperTheory.Lit.linnik": ("Development.AbelianVarietyTheory.PublishedTheorems.PublishedFoundations.PrimesInProgressionNonempty", "Linnik"),
}
ROOT = "UpperTheory.LiteratureTheorems.every_character_of_literature_of_vWin"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def exact_sources(repo, archive, owners):
    paths = {"src/" + m.replace(".", "/") + ".lean": m for m in owners}
    env = dict(os.environ, GIT_NO_LAZY_FETCH="1", GIT_TERMINAL_PROMPT="0")
    args = ["git", "-C", str(repo), "ls-tree", "-z", "-r", REV, "--", *sorted(paths)]
    tree = subprocess.check_output(args, env=env)
    source_ids = {}
    for entry in tree.split(b"\0"):
        if entry:
            header, path = entry.split(b"\t", 1)
            mode, kind, oid = header.split()
            assert mode == b"100644" and kind == b"blob"
            source_ids[path.decode()] = oid.decode()
    assert set(paths) == set(source_ids)
    assert sha(archive) == SOURCE
    result = {}
    with tarfile.open(archive, "r|gz") as tar:
        for item in tar:
            path = item.name.partition("/")[2]
            if path not in paths:
                continue
            assert item.isfile() and paths[path] not in result
            data = tar.extractfile(item).read()
            git_blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
            assert source_ids[path] == git_blob
            result[paths[path]] = dict(path=path, git_blob=git_blob, source_bytes=len(data), sha256=digest(data))
            for owner, short in EXAMPLES.values():
                if owner == paths[path]:
                    key = "def " + short + " : Prop :="
                    hits = [i for i, line in enumerate(data.decode().splitlines(), 1) if line.strip() == key]
                    assert len(hits) == 1, (short, hits)
                    result[owner]["statement_definition_line"] = hits[0]
    assert set(result) == set(owners)
    return result


def stored_owner(name, work, inputs, reader, binary, rows):
    cache_key, filename, expected = rows[name]
    receipt = load(work / "measurements" / (filename + ".json"))
    assert receipt["module"] == name and receipt["archive_sha256"] == expected
    archive = next(p for p in (inputs / filename, work / filename, work / "archives" / filename) if p.is_file())
    assert sha(archive) == expected
    prefix = work / "objects" / filename[:-5] / "lib" / name.split(".")[-1]
    parts = {}
    for ext in PARTS:
        path = Path(str(prefix) + ext)
        assert path.is_file() == (ext in receipt["parts"])
        if path.is_file():
            parts[ext] = sha(path)
            assert parts[ext] == receipt["parts"][ext]["sha256"]
    # Decode a fresh copy so the object identity does not rest solely on the
    # per-object measurement file that came from the original restoration.
    with TemporaryDirectory(prefix="owner-leantar-", dir=work) as tmp:
        lib, ir = Path(tmp)/"lib", Path(tmp)/"ir"
        lib.mkdir()
        ir.mkdir()
        job = [dict(file=str(archive), hash=cache_key, base=[str(lib), str(ir)])]
        subprocess.run([binary.with_name("leantar"), "--jobs", "1", "-f", "-x", "-j", "-"],
                       input=json.dumps(job), text=True, check=True, capture_output=True)
        extracted = {ext: sha(lib / (prefix.name + ext)) for ext in PARTS if (lib / (prefix.name + ext)).is_file()}
        assert extracted == parts, name
        data = subprocess.check_output([binary, "--run", reader, lib / (prefix.name + ".olean")],
                                       env=dict(os.environ, LEAN_NUM_THREADS="1"))
    decls = defaultdict(list)
    for line in data.splitlines():
        row = json.loads(line)
        decls[row["name"]].append(row)
    return (dict(archive=filename, archive_sha256=expected, restored_parts=parts,
                 inspector_stdout_sha256=digest(data)), decls)


def body(decls, name):
    with_body = [r for r in decls[name] if r["value_refs"] is not None]
    assert with_body, name
    # A public definition can be repeated in public, server, and private regions.
    # Compare the observable projection, keeping every region where the body occurs.
    last = max(with_body, key=lambda r: r["part"])
    for row in with_body:
        assert all(row[k] == last[k] for k in ("kind", "type_refs", "value_refs")), name
    return dict(**last, parts_with_body=sorted(r["part"] for r in with_body))


def audit(args):
    w = args.work.resolve()
    cases = load(w / args.cases)
    assert len({c["name"] for c in cases}) == len(cases)
    lean = args.bin.resolve() / "lean"
    reader = Path(__file__).with_name("ReadModule.lean").resolve()
    assert sha(lean) == LEAN and sha(lean.with_name("leantar")) == LEANTAR
    inputs = args.inputs.resolve()
    rows = manifest(inputs)
    assert sha(args.headers) == HEADERS
    graph = dict(map(json.loads, args.headers.open()))
    names = sorted({FIRST, *(c["owner"] for c in cases)})
    examples = {n: v for n, v in EXAMPLES.items() if n in {c["name"] for c in cases}}
    sources = exact_sources(args.repo, inputs / "provider-source.tar.gz", sorted(set(names) | {owner for owner, _ in examples.values()}))
    owners = {}
    first, decls = stored_owner(FIRST, w, inputs, reader, lean, rows)
    first.update(source=sources[FIRST])
    owners[FIRST] = first
    targets = {}
    for owner in sorted({c["owner"] for c in cases}):
        facts, owner_decls = stored_owner(owner, w, inputs, reader, lean, rows)
        assert owner in graph[FIRST]
        reachable = closure(graph, owner)
        owners[owner] = dict(**facts, source=sources[owner], source_import_closure=len(reachable))
        for case in (c for c in cases if c["owner"] == owner):
            target = case["name"]
            proof = body(owner_decls, target)
            assert len(reachable) == case["closure"]
            path = case["value_path"]
            assert path[0] == ROOT and path[-1] == target and len(path) >= 2
            edges = []
            for src, dest in zip(path, path[1:]):
                src_body = body(decls, src)
                assert dest in src_body["value_refs"], (src, dest)
                edges.append(dict(source=src, source_kind=src_body["kind"], part=src_body["part"], target=dest))
            targets[target] = dict(owner=owner, kind=proof["kind"], part=proof["part"],
                                   parts_with_body=proof["parts_with_body"], body_constant_count=len(proof["value_refs"]), type_constants=proof["type_refs"],
                                   value_edges=edges)
    kinds = dict(sorted(Counter(t["kind"] for t in targets.values()).items()))
    write(w / args.output, dict(provider=REV, source_archive_sha256=SOURCE,
          cache_manifest_sha256=MANIFEST, headers_sha256=HEADERS, lean_sha256=LEAN, leantar_sha256=LEANTAR,
          reader_sha256=sha(reader), cases_sha256=sha(w/args.cases), frontier_module=FIRST,
          frontier_declaration=ROOT, target_count=len(targets), target_kinds=kinds,
          distinct_target_owners=len(owners)-1, owners=owners, targets=targets,
          statement_examples={n: dict(statement_module=m, declaration=d, source=sources[m]) for n, (m, d) in examples.items()},
          scope="Every displayed path edge occurs in a stored expression value. Value subexpressions may contain types. A definition of a proposition contributes its body but does not assert that proposition. Source identity and object ownership are separate from elaboration and independent replay."))
    print(f"Validated {len(targets)} declaration paths in {len(owners)-1} target-owner modules. Kinds {kinds}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for flag in ("work", "inputs", "repo", "headers", "bin"):
        parser.add_argument("--" + flag, type=Path, required=True)
    parser.add_argument("--cases", default="branches-500.json")
    parser.add_argument("--output", default="owner-audit-500.json")
    audit(parser.parse_args())
