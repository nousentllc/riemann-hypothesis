"""Load the unmodified wrapper against the two measured provider inputs and record the import boundary."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time
from urllib.request import urlopen

BOX = "Development.AutomorphicArithmetic.CharacterBoxes."


def sha(path):
    with path.open("rb") as handle:
        return hashlib.file_digest(handle, "sha256").hexdigest()


def probe(args):
    bins, lls, inputs, work = (p.resolve() for p in (args.bin, args.lls, args.cache_inputs, args.work))
    cls = args.class_build.resolve() / ".lake/build/lib/lean"
    premise = args.premise_build.resolve()
    assert (premise / "Statements.olean").is_file()
    class_module = "Development.AbelianVarietyTheory.Proofs.HomogeneousIdeals.DedekindZetaEqSumRealEisenstein"
    class_object = (cls / Path(*class_module.split("."))).with_suffix(".olean")
    assert class_object.is_file()
    wrapper = Path("Unconditional/LLSUnconditional.lean")
    wrapper_sha = sha(lls / wrapper)
    assert wrapper_sha == "d0455ece9203cc5f868669a53d47302a2b2dbb8f376758f36ce3473f17920693"
    assert sha(bins / "lean") == "a4c5d3dfc1672faf014e59bd17724035259ff0d22a4ffbdf5a75e142f564817e"
    manifest = inputs / "ci-modules.jsonl.gz"
    assert sha(manifest) == "af49e586c8a073ca0de4669cc68e32604a014b00bf574c931b0a47c2d0fe81f9"
    with gzip.open(manifest, "rt") as entries:
        next(entries)
        rows = {row[0]:row[1:] for row in map(json.loads, entries)}
    lib, ir = work / "lib/lean", work / "ir"
    modules = ["Main"]
    if args.level in ("strip", "conclusion"):
        modules.extend([BOX + "HalfPlane", BOX + "ClaimStrip"])
    if args.level == "conclusion":
        modules.append(BOX + "MainConclusion")
    work.mkdir(parents=True, exist_ok=True)
    if lib.exists() and any(lib.rglob("*.olean")):
        existing = {str(p.relative_to(lib)) for p in lib.rglob("*.olean")}
        expected = {name.replace(".", "/") + ".olean" for name in modules}
        if existing != expected:
            raise ValueError("Use a separate directory for each distinct set of restored modules")
    archives, job = {}, []
    for module in modules:
        dep_hash, filename, checksum = rows[module]
        archive = inputs / filename
        if not archive.exists():
            if not args.fetch or module == "Main":
                raise ValueError("Missing manifest-bound artifact: " + filename)
            url = "https://rh-cache.taucetiproject.org/artifacts/leanprover-community/riemann-hypothesis/" + filename[:-5] + ".art"
            with urlopen(url, timeout=60) as res:
                payload = res.read(4 * 1024 * 1024)
            assert hashlib.sha256(payload).hexdigest() == checksum
            archive.write_bytes(payload)
        assert sha(archive) == checksum
        archives[module] = dict(bytes=archive.stat().st_size, sha256=checksum)
        rel = Path(*module.split(".")).parent
        dests = [lib / rel, ir / rel]
        for dest in dests:
            dest.mkdir(parents=True, exist_ok=True)
        job.append(dict(file=str(archive), hash=dep_hash, base=list(map(str, dests))))
    subprocess.run([bins / "leantar", "--jobs", "1", "-f", "-x", "-j", "-"],
                   input=json.dumps(job), text=True, check=True, cwd=work)
    main_object = lib / "Main.olean"
    assert main_object.is_file()
    base = dict(os.environ, PATH=str(bins) + os.pathsep + os.environ["PATH"], LEAN_NUM_THREADS="1")
    paths = subprocess.check_output([bins / "lake", "env", "printenv", "LEAN_PATH"],
                                    cwd=lls, env=base, text=True).strip().split(os.pathsep)
    env = dict(base, LEAN_PATH=os.pathsep.join(map(str, [lib, premise, cls, *[(lls / p).resolve() for p in paths]])))
    start = time.monotonic()
    run = subprocess.run([bins / "lean", wrapper], cwd=lls, env=env,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    elapsed = round(time.monotonic() - start, 3)
    raw = work / "wrapper.raw.log"
    raw.write_bytes(run.stdout)
    output = raw.read_text()
    missing = re.search(r"of module ([A-Za-z0-9_.]+) does not exist", output)
    prefix = re.search(r"unknown module prefix '([^']+)'", output)
    if run.returncode != 1 or not (missing or prefix):
        raise ValueError("Expected an unavailable import. Inspect the raw result.")
    module = (missing or prefix)[1]
    matches = sorted(name for name in rows if name == module or name.startswith(module + "."))
    assert matches
    local_lls = lls / ".lake/build/lib/lean/LLS.olean"
    diagnostic = next(line for line in output.splitlines() if "error:" in line)
    diagnostic = re.sub(r"object file '[^']+'", "object file '<local object path>'", diagnostic)
    assert str(lls.parent) not in diagnostic and str(work.parent) not in diagnostic
    result = dict(wrapper_sha256=wrapper_sha, command=["lean",str(wrapper)],
                  lean_sha256=sha(bins/"lean"), leantar_sha256=sha(bins/"leantar"),
                  provider_manifest_sha256=sha(manifest), main_archive_sha256=archives["Main"]["sha256"],
                  restored_inputs=archives,
                  main_object_bytes=main_object.stat().st_size, main_object_sha256=sha(main_object),
                  source_built_class_object_sha256=sha(class_object), statement_object_sha256=sha(premise/"Statements.olean"),
                  lls_object_sha256=sha(local_lls) if local_lls.is_file() else None,
                  exit=run.returncode, wall_seconds=elapsed, diagnostic_kind="missing module" if missing else "unknown prefix",
                  missing_name=module, manifest_matches=len(matches), public_diagnostic=diagnostic,
                  raw_diagnostic_sha256=sha(raw))
    (work / "probe-result.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for arg in ("bin","lls","cache-inputs","class-build","premise-build","work"):
        p.add_argument("--" + arg, type=Path, required=True)
    p.add_argument("--level", choices=("root","strip","conclusion"), default="root")
    p.add_argument("--fetch", action="store_true", help="retrieve missing named public manifest-bound inputs")
    probe(p.parse_args())
