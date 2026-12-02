"""Check the final conditional consequences with their full axiom closures."""
from concurrent.futures import ThreadPoolExecutor
import argparse
import os
from pathlib import Path
import re
import sys

from audit_remaining import CONSUMER_SUPPORT
from replay_remaining import timed, write, prepare, STANDARD

PREFIX = "FM06.FinalFinite"
OLD = "FM06.Chunk0.Consumers"
NATIVE = {f"LLS.chunk2_ok_{i}._native.native_decide.ax_1_1" for i in range(1,4)}
NEW_ROOTS = [f"{PREFIX}.{name}" for name in ("bach","miller","finite")]


def replay(args):
    sys.path.insert(0,str(args.records.resolve()/"chunk0"))
    from audit_stream import inspect

    bins, basic, support, environment = prepare(args)
    build = args.build.resolve(strict=True)
    receipts = args.receipts.resolve()
    receipts.mkdir(parents=True, exist_ok=True)
    write(receipts/"environment.json",environment)
    env = {**basic,"LEAN_PATH":os.pathsep.join(map(str,[build,*support]))}
    def run(label, tool, *cmd, export=None):
        return timed(receipts,build,env,bins,label,tool,*cmd,export=export)
    module="RemainingConsumers"
    if not args.export_only:
        run(module,"lean","-o",f"{module}.olean",f"{module}.lean")
    log=(receipts/f"{module}.log").read_text()
    found={name:{entry.strip() for entry in value.split(",")} for name,value in
           re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]+)\]",log)}
    delta={}
    for name in ("bach","miller","finite"):
        before,after=found[f"{OLD}.{name}"],found[f"{PREFIX}.{name}"]
        assert before==STANDARD|NATIVE and after==STANDARD,(name,before,after)
        delta[name]=dict(before=sorted(before),after=sorted(after),removed=sorted(before-after))
    assert all(found[f"{PREFIX}.field{i}"]==STANDARD for i in range(1,4))
    assert log.count("hGRH : Erdos985.DirichletLNonvanishingRightOfHalf")==2
    assert "Ankeny.BachSubgroupBound 2" in log and "Miller.MillerStatement 2" in log
    write(receipts/"axiom-delta.json",delta)
    if args.build_only:
        return
    stream=build/"remaining-consumers.ndjson"
    exported=run("export","leanexport",module,"--",*NEW_ROOTS,export=stream)
    audit=inspect(stream,{**exported,"command":[*exported["command"],*CONSUMER_SUPPORT]})
    write(receipts/"stream-audit.json",audit)
    with ThreadPoolExecutor(2) as pool:
        lean=pool.submit(run,"leanchecker","leanchecker","--from-export",stream.name)
        conron=pool.submit(run,"conron","con-ron","--verified",f"--jobs={args.conron_jobs}",
                           "--progress=1000",stream.name)
        l,r=lean.result(),conron.result()
    assert "kernel accepts" in (receipts/"leanchecker.log").read_text()
    count=int(re.search(r"accepted (\d+) declarations \(--verified\)",(receipts/"conron.log").read_text())[1])
    write(receipts/"result.json",dict(**audit, lean=l["wall_seconds"], conron=r["wall_seconds"], declarations=count))


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for name in ("records","frontier","build","receipts","bin","lls"):
        p.add_argument(f"--{name}",type=Path,required=True)
    p.add_argument("--support",type=Path,action="append",required=True)
    p.add_argument("--conron-jobs",type=int,default=3)
    p.add_argument("--build-only",action="store_true")
    p.add_argument("--export-only",action="store_true")
    replay(p.parse_args())
