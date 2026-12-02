"""Build the new segment with pinned prior modules and verify its exported proof."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import time

from audit_stream import inspect


ROOTS = [
    "FM06.Lower.C0.all_blocks", "FM06.Lower.C0.row_count", "FM06.Lower.C0.linked_segment",
    "FM06.Lower.C0.go_segment", "FM06.Lower.C0.sound", "FM06.Lower.C0.peel_tail",
]


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ["workspace", "stretch", "build", "receipts"]:
        parser.add_argument(name, type=Path)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--conron-jobs", type=int, default=2)
    parser.add_argument("--parallel-checkers", action="store_true",
                        help="Replay one export with both checkers concurrently.")
    parser.add_argument("--first-family", action="store_true")
    parser.add_argument("--bin", type=Path)
    parser.add_argument("--lls", type=Path)
    parser.add_argument("--support", type=Path, action="append", default=[])
    parser.add_argument("--prepare-support", type=Path)
    parser.add_argument("--assemble-only", action="store_true")
    parser.add_argument("--build-only", action="store_true")
    parser.add_argument("--linked-segment", type=Path,
                        help="Build and export this linked segment after compiling the generated segment.")
    parser.add_argument("--composition-only", action="store_true")
    parser.add_argument("--composition-file", type=Path)
    parser.add_argument("--export-root", action="append", default=[],
                        help="Include an additional qualified theorem name in the export.")
    parser.add_argument("--support-proof", action="append", default=[],
                        help="Require a supporting proof body in the export before running the checkers.")
    parser.add_argument("--order-probe-only", action="store_true")
    parser.add_argument("--module-prefix", default="Chunk0")
    parser.add_argument("--join-prefix", action="store_true")
    args = parser.parse_args()
    if args.join_prefix and args.module_prefix != "Chunk0Mid":
        parser.error("--join-prefix requires --module-prefix Chunk0Mid")
    if args.linked_segment and (args.join_prefix or args.build_only):
        parser.error("--linked-segment requires its own export")
    if args.composition_file and not args.composition_only and (args.build_only or args.linked_segment or args.join_prefix):
        parser.error("--composition-file requires its own export or --composition-only")
    workspace = args.workspace.resolve()
    stretch = args.stretch.resolve()
    build = args.build.resolve()
    receipts = args.receipts.resolve()
    receipts.mkdir(parents=True, exist_ok=True)
    pins = workspace / "FM06_2026-11-30/private_sources"
    bindir = args.bin.resolve() if args.bin else pins / "lean-4.36.0-darwin_aarch64/bin"
    lls = args.lls.resolve() if args.lls else pins / "lls-grh-649ccd812871bba1c41e7a9783ac267d4bdce574"
    dep_paths = [p.resolve() for p in args.support] or [
        workspace / f"FM06_W03_{name}_run" for name in ("lower", "chunk11", "chunk13", "dyadic", "uniform", "chunk4")
    ]
    env = dict(os.environ, PATH=str(bindir) + os.pathsep + os.environ["PATH"],
               LEAN_NUM_THREADS="1")
    version = subprocess.check_output([bindir / "lean", "--version"], text=True, env=env).strip()
    assert "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" in version
    path = subprocess.check_output([bindir / "lake", "env", "printenv", "LEAN_PATH"],
                                   cwd=lls, env=env, text=True).strip()
    env["LEAN_PATH"] = os.pathsep.join(
        [str(build), str(stretch), *[str(p) for p in dep_paths],
         *[str(lls / p) for p in path.split(os.pathsep)]]
    )
    environment = dict(lean=version, threads=1,
                       tools={name: digest(bindir / name)
                              for name in ("lean", "leanexport", "leanchecker", "con-ron")})
    (receipts / "environment.json").write_text(json.dumps(environment, indent=2) + "\n")

    def run(label, tool, *command, output=None):
        log = receipts / f"{label}.log"
        started = time.monotonic()
        timestamp = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
        with log.open("wb") as stream:
            stdout = output.open("wb") if output else stream
            try:
                code = subprocess.run([bindir / tool, *command], cwd=build, env=env, stdout=stdout,
                                      stderr=stream).returncode
            finally:
                if output:
                    stdout.close()
        row = dict(label=label, command=[tool, *map(str, command)], started_utc=timestamp,
                   exit=code, wall_seconds=round(time.monotonic() - started, 3),
                   log_sha256=digest(log))
        if output:
            row.update(stream_sha256=digest(output), stream_bytes=output.stat().st_size)
        (receipts / f"{label}.json").write_text(json.dumps(row, indent=2) + "\n")
        print(json.dumps(row), flush=True)
        if code:
            raise RuntimeError(f"{label} failed, exit {code}")
        return row

    def build_module(name):
        run(name, "lean", "-o", f"{name}.olean", f"{name}.lean")

    if args.composition_only:
        source = (args.composition_file.resolve() if args.composition_file
                  else Path(__file__).with_name("Chunk0Composition.lean"))
        shutil.copyfile(source, build / source.name)
        build_module(source.stem)
        return

    if args.order_probe_only:
        source = Path(__file__).with_name("Chunk0OrderProbe.lean")
        shutil.copyfile(source, build / source.name)
        build_module(source.stem)
        return

    if args.prepare_support:
        records = args.prepare_support.resolve()
        for module, folder in (
            ("BFSComplete", "chunk11"), ("EightFactors", "uniform"),
            ("BoundedTable", "dyadic"), ("UniformTools", "dyadic"),
            ("FamilyTools", "uniform"), ("CapBridge", "uniform"),
            ("FastLogs", "uniform"), ("FastPrimeTable", "uniform"),
            ("WeightTable", "uniform"), ("WeightData", "uniform"),
            ("UnitLift", "chunk11"), ("SearchCharacterization", "chunk11"),
            ("SeedLift", "lower"), ("BudgetBridge", "uniform"),
            ("SieveBridge", "chunk11"), ("ChunkTools", "uniform"),
            ("FamilyRows", "lower"), ("OrderWitness", "chunk4"), ("OrderPrimitive", "chunk4"),
        ):
            source = records / folder / f"{module}.lean"
            shutil.copyfile(source, build / source.name)
            build_module(module)

    bridge = Path(__file__).with_name("Chunk0CRT.lean")
    def build_family(stem):
        build_module(stem.replace("Family", "Lift"))
        build_module(stem)

    if not args.assemble_only:
        shutil.copyfile(bridge, build / bridge.name)
        build_module("Chunk0CRT")
        families = sorted(path.stem for path in build.glob(f"{args.module_prefix}Family*.lean"))
        first_lift = build / f"{families[0].replace('Family', 'Lift')}.lean"
        if first_lift.read_text().startswith("import Chunk0Stage\n"):
            stage = Path(__file__).with_name("Chunk0Stage.lean")
            shutil.copyfile(stage, build / stage.name)
            build_module(stage.stem)
        if args.first_family:
            build_family(families[0])
            return
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            list(pool.map(build_family, families))
    module = args.module_prefix + "Segment"
    roots = ROOTS
    if args.module_prefix != "Chunk0":
        roots = [name.replace("FM06.Lower.C0.", f"FM06.Lower.C0.{args.module_prefix}.")
                 for name in ROOTS]
    build_module(module)
    if args.build_only:
        return
    if args.linked_segment:
        source = args.linked_segment.resolve()
        shutil.copyfile(source, build / source.name)
        module = source.stem
        build_module(module)
        roots = [name.replace("FM06.Lower.C0.", f"FM06.Lower.C0.{module}.") for name in ROOTS]
    elif args.join_prefix:
        source = Path(__file__).with_name("Chunk0AlternateLow.lean")
        shutil.copyfile(source, build / source.name)
        module = source.stem
        build_module(module)
        roots = [f"FM06.Chunk0.Alternate.{name}" for name in (
            "low_good2", "go_low", "go_low_neg", "chunk0_iff_tail1024",
            "chunk0_good2_of_tail1024", "low_blockOK",
        )] + [f"FM06.Chunk0.{name}" for name in (
            "prefix_blockOK", "go_prefix", "go_prefix_neg",
            "checkChunk_clipped_false", "chunk0_iff_tail",
        )]
    if args.composition_file:
        source = args.composition_file.resolve()
        shutil.copyfile(source, build / source.name)
        module = source.stem
        build_module(module)
    export = build / "chunk0_segment.ndjson"
    receipt = run("export_segment", "leanexport", module, "--", *roots, *args.export_root, output=export)
    manifest = inspect(export, {**receipt, "command": [*receipt["command"], *args.support_proof]})
    if args.support_proof:
        supporting = {name: manifest["roots"][name] for name in args.support_proof}
        link = dict(stream_sha256=manifest["sha256"], supporting_proofs=supporting)
        (receipts / "link-audit.json").write_text(json.dumps(link, indent=2) + "\n")
        manifest["roots"] = {name: manifest["roots"][name] for name in receipt["command"][3:]}
    (receipts / "stream-audit.json").write_text(json.dumps(manifest, indent=2) + "\n")
    lean = ("leanchecker_segment", "leanchecker", "--from-export", export.name)
    conron = ("conron_segment", "con-ron", "--verified", f"--jobs={args.conron_jobs}",
              "--progress=400", export.name)
    if args.parallel_checkers:
        with ThreadPoolExecutor(max_workers=2) as pool:
            checks = [pool.submit(run, *command) for command in (lean, conron)]
            for check in checks:
                check.result()
    else:
        run(*lean)
        run(*conron)


if __name__ == "__main__":
    main()
