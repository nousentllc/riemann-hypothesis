"""Read the exact serialized type of the proof-bearing Bach declaration from its original prefix.

Stop the scratch decoder after capturing the required early expression; the complete base
is independently authenticated by the full-stream recovery. Resolve names and universes.
"""
import argparse
from array import array
import hashlib
import json
import mmap
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
from link_export import transform_expr,table_name
TARGET=17567188
HERE=Path(__file__).resolve().parent

def extract(a):
    scratch=a.work.resolve();scratch.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryFile(dir=scratch) as store, (scratch/"decoder.err").open("wb") as log:
        reading=subprocess.Popen([sys.executable,"-Bu",str(HERE/"recover_and_link.py"),"--archive",str(a.archive.resolve()),
            "--recovery",str(a.recovery.resolve()),"--work",str(scratch),"--emit","--suffix",str(a.suffix.resolve()),
            "--receipt",str(scratch/"unused-complete.json")],stdout=subprocess.PIPE,stderr=log,start_new_session=True)
        prefix_hash=hashlib.sha256()
        # Read to the exact record using a distinctive integer key, never a substring of a larger identifier.
        token=b'"ie":'+str(TARGET).encode()
        carry=b"";seen=False
        try:
            while block:=reading.stdout.read(4<<20):
                raw=carry+block;end=raw.rfind(b"\n")+1;carry=raw[end:];raw=raw[:end]
                where=raw.find(token)
                while where>=0:
                    start=raw.rfind(b"\n",0,where)+1;stop=raw.index(b"\n",where)+1
                    row=json.loads(raw[start:stop])
                    if row.get("ie")==TARGET:
                        raw=raw[:stop];seen=True;break
                    where=raw.find(token,where+len(token))
                store.write(raw);prefix_hash.update(raw)
                if seen:break
            if not seen:raise ValueError("Type record missing")
        finally:
            os.killpg(reading.pid,signal.SIGTERM);reading.stdout.close();reading.wait()
        size=store.tell();store.flush()
        offsets=array("I")
        # The small type DAG is gathered first; resolve only names it actually uses on a second scan.
        with mmap.mmap(store.fileno(),0,access=mmap.ACCESS_READ) as mm:
            while raw:=mm.readline():
                if raw.startswith((b'{"ie":',b'{"const":',b'{"app":',b'{"bvar":',b'{"forallE":')):
                    offsets.append(mm.tell()-len(raw))
            if len(offsets)!=TARGET+1 or size>=2**32:raise ValueError("Unexpected prefix geometry")
            wanted_names=set(); wanted_levels=set()
            def rawtree(i):
                mm.seek(offsets[i]);r=json.loads(mm.readline())
                if r["ie"]!=i:raise ValueError("Expression identity")
                def mark(bucket,x):bucket.add(x);return x
                return transform_expr(r,lambda n:mark(wanted_names,n),rawtree,lambda l:mark(wanted_levels,l))
            rawtree(TARGET)
            parents=array("I",[0]);components=[None];levels={0:"zero"}
            mm.seek(0)
            for raw in iter(mm.readline,b""):
                if raw.startswith(b'{"in":'):
                    r=json.loads(raw);p,k,s=table_name(r)
                    if r["in"]!=len(parents):raise ValueError("Name order")
                    parents.append(p);components.append(s)
                elif raw.startswith(b'{"il":'):
                    r=json.loads(raw);k,=(k for k in r if k!="il");v=r[k]
                    levels[r["il"]]=(k,v)
            def name(i):
                s=[]
                while i:s.append(str(components[i]));i=parents[i]
                return ".".join(reversed(s))
            def level(i):
                if not i:return "zero"
                k,v=levels[i]
                return {k:name(v) if k=="param" else ([level(x) for x in v] if isinstance(v,list) else level(v))}
            def resolved(i):
                mm.seek(offsets[i]);return transform_expr(json.loads(mm.readline()),name,resolved,level)
            typ=resolved(TARGET)
            a.output.write_text(json.dumps(dict(source_type_id=TARGET,source_proof_id=1072862045,
                prefix_bytes_read=size,prefix_sha256=prefix_hash.hexdigest(),resolved_type=typ),indent=2)+"\n")
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for k in ("archive","recovery","suffix","work","output"):p.add_argument("--"+k,type=Path,required=True)
    extract(p.parse_args())
