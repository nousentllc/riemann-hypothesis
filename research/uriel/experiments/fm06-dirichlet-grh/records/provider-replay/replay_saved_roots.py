"""Replay a complete, explicitly named prefix of the saved Lean export."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re

from provider_restore import load, sha, write
from replay_branches import STANDARD, inspect_roots, measured


def replay(work, bins, toolchain, count):
    work, bins = work.resolve(), bins.resolve()
    index = load(work / "interrupted-index.json")
    source = work / "runs/500/branches.paused-20261202T1327.ndjson"
    assert sha(source) == index["sha256"]
    records = sorted(index["complete_target_records"].items(), key=lambda item: item[1]["byte_end_exclusive"])
    if not 1 <= count <= len(records):
        raise ValueError("Requested range is outside the observed complete records")
    names = [name for name, _ in records[:count]]
    end = records[count-1][1]["byte_end_exclusive"]
    out = work / "runs" / f"saved-first-{count}"
    evidence = out / "evidence"
    evidence.mkdir(parents=True, exist_ok=True)
    assert {name:sha(bins / name) for name in load(toolchain)["sha256"]} == load(toolchain)["sha256"]
    file = out / "roots.ndjson"
    if not file.exists():
        temp = out / "roots.copying"
        with source.open("rb") as src, temp.open("wb") as dst:
            remaining = end
            while remaining:
                data = src.read(min(remaining, 4 << 20))
                if not data:
                    raise ValueError("Saved file ended before the declared boundary")
                dst.write(data)
                remaining -= len(data)
        os.replace(temp, file)
    assert file.stat().st_size == end
    with source.open("rb") as src, file.open("rb") as dst:
        while data := dst.read(4 << 20):
            if data != src.read(len(data)):
                raise ValueError("Saved prefix differs")
    with file.open("rb") as fp:
        fp.seek(-1, 2)
        assert fp.read() == b"\n"
    h = sha(file)
    record = dict(command=["saved-prefix","--roots","--",*names],stream_bytes=end,stream_sha256=h)
    audited = inspect_roots(file, record, STANDARD)
    for name, rec in records[:count]:
        assert audited["roots"][name] == {key: rec[key] for key in ("kind","type_id","value_id")}
    readback = work / "runs/500/evidence/readback.log"
    assertions = dict(re.findall(r"^'(.+?)' depends on axioms:\s*\[([^\]]+)\]",readback.read_text(),re.M))
    assert all({v.strip() for v in assertions[name].split(",")} == STANDARD for name in names)
    write(evidence/"stream-audit.json", audited)
    facts = dict(targets=names,source_sha256=index["sha256"],source_bytes=index["bytes"],
                 first_byte=0,exclusive_end=end,readback_sha256=sha(readback),stream=audited,
                 tool_sha256=load(toolchain)["sha256"])
    for tag, command, phrase in (("leanchecker",[bins/"leanchecker","--from-export",file.name],"Lean default kernel accepts the solution"),
              ("conron",[bins/"con-ron","--verified","--jobs=2",file.name],"con-ron: accepted")):
        receipt=evidence/(tag+".json")
        if receipt.exists():
            rc=load(receipt)
            assert rc["log_sha256"]==sha(evidence/(tag+".log")) and rc["stderr_sha256"]==sha(evidence/(tag+".stderr"))
        else:
            rc=measured(tag,command,out,os.environ.copy(),evidence,check=False)
        facts[tag]=rc
        facts.setdefault("terminal_acceptance",{})[tag]=rc["exit"]==0 and phrase in (evidence/(tag+".log")).read_text()
    assert sha(file)==h
    write(evidence/"result.json",facts)
    print(json.dumps(dict(names=names,stream_bytes=end,sha256=h,verdicts=facts["terminal_acceptance"])),flush=True)

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ("work","bin","toolchain"):parser.add_argument("--"+name,type=Path,required=True)
    parser.add_argument("--count",type=int,required=True)
    opts=parser.parse_args()
    replay(opts.work,opts.bin,opts.toolchain,opts.count)
