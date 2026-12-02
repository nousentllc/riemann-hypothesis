"""Replay the eighteen local index-two certificates on the campaign toolchain."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import sys

from replay_remaining import prepare, read, timed, write, STANDARD


def replay(args):
    sys.path.insert(0,str(args.records.resolve()/"chunk0"))
    from audit_stream import inspect

    toolchain,basic,paths,environment=prepare(args)
    work=args.build.resolve(strict=True)
    receipts=args.receipts.resolve()
    receipts.mkdir(parents=True,exist_ok=True)
    write(receipts/"environment.json",environment)
    env={**basic,"LEAN_PATH":os.pathsep.join(map(str,[work,*paths]))}
    def run(label,tool,*arguments,export=None):
        return timed(receipts,work,env,toolchain,label,tool,*arguments,export=export)
    run("RemainingHalfOrder","lean","-o","RemainingHalfOrder.olean","RemainingHalfOrder.lean")
    values=read(work/"half-order-test-inputs.json")
    roots=[f"FM06.RemainingEven.reaches_Q{v['q']}_N{v['n']}" for v in values]
    readback=(receipts/"RemainingHalfOrder.log").read_text()
    assert len(roots)==18
    assert all(f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" in readback
               for name in roots)
    stream=work/"half-order.ndjson"
    export=run("export","leanexport","RemainingHalfOrder","--",*roots,export=stream)
    audit=inspect(stream,export,STANDARD)
    with ThreadPoolExecutor(2) as pool:
        l=pool.submit(run,"leanchecker","leanchecker","--from-export",stream.name)
        r=pool.submit(run,"conron","con-ron","--verified","--jobs=1","--progress=1000",stream.name)
        lean,conron=l.result(),r.result()
    assert "kernel accepts" in (receipts/"leanchecker.log").read_text()
    accepted=re.search(r"accepted (\d+) declarations \(--verified\)",(receipts/"conron.log").read_text())
    assert accepted
    write(receipts/"result.json",dict(**audit, lean=lean["wall_seconds"],
                                      conron=conron["wall_seconds"],declarations=int(accepted[1])))


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for name in ("records","frontier","build","receipts","bin","lls"):
        p.add_argument(f"--{name}",type=Path,required=True)
    p.add_argument("--support",type=Path,action="append",required=True)
    replay(p.parse_args())
