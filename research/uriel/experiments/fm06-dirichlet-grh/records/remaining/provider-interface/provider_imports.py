"""Measure the two wrapper imports using pinned Git blobs and Lake's own Lean header parser."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import subprocess
import tarfile

from check_provider_inputs import IMPORTS, REVISION


def measure(repo, archive, lean, work):
    raw = subprocess.check_output(["git", "-C", repo, "ls-tree", "-rz", REVISION, "src"])
    blobs = {}
    for entry in raw.split(b"\0"):
        if entry:
            mode_and_id, name = entry.split(b"\t", 1)
            if name.endswith(b".lean"):
                mode, kind, oid = mode_and_id.split()
                assert mode == b"100644" and kind == b"blob"
                blobs[name.decode()] = oid.decode()
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    assert "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" in version
    work.mkdir(parents=True, exist_ok=True)
    header_log = work / "import-headers.jsonl"
    sizes = {}
    files = set()
    prefix = f"riemann-hypothesis-{REVISION}/"
    with header_log.open("wb") as out, (work / "header-parser.log").open("wb") as err:
        with subprocess.Popen([lean, "--run", Path(__file__).with_name("ReadHeaders.lean")],
                              stdin=subprocess.PIPE, stdout=out, stderr=err) as proc:
            with tarfile.open(archive, mode="r|gz") as tar:
                for member in tar:
                    if not member.name.startswith(prefix + "src/") or not member.name.endswith(".lean"):
                        continue
                    path = member.name[len(prefix):]
                    assert member.isreg() and path in blobs and path not in files
                    files.add(path)
                    data = tar.extractfile(member).read()
                    blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
                    assert blob == blobs[path], path
                    module = path[4:-5].replace("/", ".")
                    assert module not in sizes
                    sizes[module] = len(data)
                    request = json.dumps([module, data.decode()], ensure_ascii=False).encode() + b"\n"
                    proc.stdin.write(request)
            proc.stdin.close()
            if proc.wait():
                raise RuntimeError("The stock Lean header parser failed. See header-parser.log.")
    assert files == blobs.keys()
    graph = {}
    with header_log.open() as result:
        for line in result:
            name, imports = json.loads(line)
            assert name in sizes and name not in graph
            graph[name] = set(imports)
    assert graph.keys() == sizes.keys()
    prefixes = {m.split(".")[0] for m in graph}
    unresolved_internal = {d for deps in graph.values() for d in deps
                           if d.split(".")[0] in prefixes and d not in graph}
    assert not unresolved_internal, sorted(unresolved_internal)[:3]
    def closure(roots):
        seen, pending = set(), list(roots)
        while pending:
            key = pending.pop()
            if key not in seen:
                seen.add(key)
                pending.extend(d for d in graph[key] if d in graph and d not in seen)
        return seen
    def stats(nodes):
        external = {d for name in nodes for d in graph[name] if d not in graph}
        return dict(modules=len(nodes), source_bytes=sum(sizes[n] for n in nodes),
                    internal_import_edges=sum(1 for n in nodes for d in graph[n] if d in nodes),
                    external_direct_imports=len(external),
                    external_imports_by_namespace=dict(sorted(Counter(d.split(".")[0] for d in external).items())),
                    module_list_sha256=hashlib.sha256("".join(n + "\n" for n in sorted(nodes)).encode()).hexdigest())
    main, class_number = (closure([root]) for root in IMPORTS)
    union = main | class_number
    with archive.open("rb") as handle:
        tar_sha = hashlib.file_digest(handle, "sha256").hexdigest()
    return dict(provider_revision=REVISION, checked_git_blobs=len(files), source_archive_bytes=archive.stat().st_size,
                source_archive_sha256=tar_sha, lean=version,
                parser="Lean.parseImports' from Lean.Elab.ParseImportsFast",
                roots={root: stats(nodes) for root, nodes in zip(IMPORTS, (main, class_number), strict=True)},
                union=stats(union), intersection=len(main & class_number),
                class_number_only=len(class_number - main), main_only=len(main - class_number),
                source_modules_outside_union=len(files) - len(union),
                scope="Source-module import closure; theorem-proof dependency, compiled size and acceptance are unmeasured.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("provider-repo", "archive", "lean", "work"):
        parser.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    print(json.dumps(measure(args.provider_repo, args.archive, args.lean, args.work), indent=2))
