"""Compile the original remaining chunks and check the exported Lean proofs."""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from hashlib import file_digest
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import sys
import time

STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def digest(path):
    with path.open("rb") as source:
        return file_digest(source, "sha256").hexdigest()


def read(path):
    return json.loads(path.read_text())


def write(path, payload):
    path.write_text(json.dumps(payload, indent=2) + "\n")


def timed(folder, cwd, environment, bindir, label, tool, *arguments, export=None):
    logfile = folder / f"{label}.log"
    stamp = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
    start = time.monotonic()
    with logfile.open("wb") as log:
        if export:
            with export.open("wb") as stream:
                code = subprocess.run([bindir / tool, *arguments], cwd=cwd, env=environment,
                                      stdout=stream, stderr=log).returncode
        else:
            code = subprocess.run([bindir / tool, *arguments], cwd=cwd, env=environment,
                                  stdout=log, stderr=subprocess.STDOUT).returncode
    receipt = dict(command=[tool,*arguments], label=label, started_utc=stamp, exit=code,
                   wall_seconds=round(time.monotonic()-start, 3), log_sha256=digest(logfile))
    if export:
        receipt.update(stream_bytes=export.stat().st_size, stream_sha256=digest(export))
    write(folder / f"{label}.json", receipt)
    if code:
        raise ValueError(f"{label} exited {code}: {logfile}")
    print(f"{cwd.name} {label}: {receipt['wall_seconds']:.3f} s", flush=True)
    return receipt


def prepare(args):
    toolchain = args.bin.resolve()
    lls = args.lls.resolve()
    basic = dict(os.environ, LEAN_NUM_THREADS="1",
                 PATH=str(toolchain)+os.pathsep+os.environ["PATH"])
    version = subprocess.check_output([toolchain/"lean","--version"],env=basic,text=True).strip()
    assert "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" in version
    found = {t: digest(toolchain/t) for t in ("lean", "leanexport", "leanchecker", "con-ron")}
    assert found == read(args.frontier/"input-pins.json")["binaries"]
    pinned = subprocess.check_output([toolchain/"lake","env","printenv","LEAN_PATH"],cwd=lls,
                                    env=basic,text=True).strip().split(os.pathsep)
    support = [p.resolve(strict=True) for p in args.support]
    paths = [*support, *(lls / p for p in pinned if (lls / p).is_dir())]
    return toolchain, basic, paths, dict(lean=version, tools=found, lean_threads=1, architecture=platform.machine())


def validate(cwd, output, data):
    label = data["modules"]["target"]
    theorem = f"FM06.Lower.C{data['chunk']}"
    readback = (output / f"{label}.log").read_text()
    found = {name:{a.strip() for a in ax.split(",")} for name, ax in re.findall(
        r"'([^']+)' depends on axioms:\s*\[([^\]]+)\]", readback)}
    assert all(found[f"{theorem}.{name}"] == STANDARD for name in ("closed","sound","all_blocks"))
    assert f"'{theorem}.row_count' does not depend on any axioms" in readback
    lo, hi = data["interval"]
    assert f"checkChunk 1024 10 {lo} {hi} = true" in readback
    assert f"{lo} ≤ q" in readback and f"q < {hi}" in readback
    return [f"{theorem}.{root}" for root in ("closed","sound","all_blocks","row_count")]


def replay(cwd, output, args, installed):
    from audit_stream import inspect
    bin_dir, basic, dependencies, env_receipt = installed
    cwd, output = cwd.resolve(), output.resolve()
    data = read(cwd / "generation.json")
    env = {**basic, "LEAN_PATH":os.pathsep.join(map(str,[cwd,*dependencies]))}
    output.mkdir(parents=True, exist_ok=True)
    write(output / "environment.json", env_receipt)
    def run(label, tool, *parameters, export=None):
        return timed(output,cwd,env,bin_dir,label,tool,*parameters,export=export)
    def compile(name):
        source = cwd / f"{name}.lean"
        assert digest(source) == data["generated_sha256"][source.name]
        previous = output / f"{name}.json"
        if previous.exists() and (cwd / f"{name}.olean").is_file():
            receipt = read(previous)
            if receipt["exit"] == 0 and receipt.get("source_sha256") == digest(source):
                return
        result = run(name,"lean","-o",f"{name}.olean",source.name)
        result["source_sha256"]=digest(source)
        write(previous,result)
    mods = data["modules"]
    limit = args.pilot or len(mods["lifts"])
    # Submit lifts and numeric modules before scheduling the dependent proof modules.
    if not args.export_only:
        with ThreadPoolExecutor(args.jobs) as pool:
            pending = [pool.submit(compile,n) for pair in zip(mods["lifts"][:limit],mods["numeric"][:limit],strict=True) for n in pair]
            for check in as_completed(pending):
                check.result()
            pending = [pool.submit(compile,n) for n in mods["families"][:limit]]
            for check in as_completed(pending):
                check.result()
        if args.pilot:
            return
        compile(mods["target"])
    roots = validate(cwd,output,data)
    if args.build_only:
        return
    stream = cwd / f"chunk{data['chunk']}.ndjson"
    exported = run("export","leanexport",mods["target"],"--",*roots,export=stream)
    support = data["reused_frontier_proofs"]
    audit = inspect(stream,{**exported,"command":[*exported["command"],*support]})
    write(output/"stream-audit.json",audit)
    with ThreadPoolExecutor(2) as pool:
        lean = pool.submit(run,"leanchecker","leanchecker","--from-export",stream.name)
        conron = pool.submit(run,"conron","con-ron","--verified",f"--jobs={args.conron_jobs}","--progress=500",stream.name)
        lean_receipt, conron_receipt = lean.result(), conron.result()
    assert "kernel accepts" in (output/"leanchecker.log").read_text()
    accepted = re.search(r"^con-ron: accepted (\d+) declarations \(--verified\)$",
                         (output/"conron.log").read_text(), re.M)
    assert accepted
    write(output/"result.json",dict(bytes=audit["bytes"],sha256=audit["sha256"],roots=roots,
          supporting_proofs=support, lean=lean_receipt["wall_seconds"],
          conron=conron_receipt["wall_seconds"], declarations=int(accepted[1])))


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for name in ("records","frontier","build","receipts","bin","lls"):
        p.add_argument(f"--{name}",type=Path,required=True)
    p.add_argument("--support",type=Path,action="append",required=True)
    p.add_argument("--jobs",type=int,default=3)
    p.add_argument("--conron-jobs",type=int,default=2)
    p.add_argument("--pilot",type=int)
    p.add_argument("--build-only",action="store_true")
    p.add_argument("--export-only",action="store_true")
    args=p.parse_args()
    sys.path.insert(0,str(args.records.resolve()/"chunk0"))
    replay(args.build,args.receipts,args,prepare(args))
