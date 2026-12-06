"""Try an unmodified checker on a sequenced regular file within local RAM and disk limits.

The parser reads forward. Its private file grows behind a producer, with a buffer ahead of the reader;
only already-consumed disk extents are released. An early EOF can never qualify as full acceptance.
"""
import argparse
import ctypes as c
import hashlib
import json
import os
from pathlib import Path
import shutil
import signal
import subprocess
import sys
import tempfile
import time

from check_stream import sha

MIB=1<<20
HERE=Path(__file__).resolve().parent

def replay(a):
    lib=c.CDLL(str(a.library.resolve()),use_errno=True)
    lib.fm_sample.argtypes=[c.c_int,c.c_uint64,c.POINTER(c.c_uint64),c.POINTER(c.c_uint64),c.POINTER(c.c_int64)]
    lib.fm_punch.argtypes=[c.c_int,c.c_int64,c.c_int64]
    scope=json.loads(a.identity.read_text())
    expected, length=scope["sha256"],scope["bytes"]
    out=a.out.resolve()
    out.mkdir(parents=True,exist_ok=True)
    measure={"checker":a.checker,"binary_sha256":sha(a.binary),"expected_sha256":expected,"expected_bytes":length,
             "memory_limit_bytes":a.memory_mib*MIB,"disk_reserve_bytes":a.reserve_mib*MIB,"peak_sampled_rss":0,
             "peak_sampled_footprint":0,"max_observed_file_offset":0,"minimum_disk_free":shutil.disk_usage(out).free}
    start=time.monotonic()
    cmd=[str(a.binary.resolve())]+(["--from-export"] if a.checker=="stock" else ["--verified","--jobs=1","--progress=60s"])
    measure["command"]=[a.binary.name,*cmd[1:],"stream.ndjson"]
    producer=None
    proc=None
    status="initializing"
    paused=False
    measure["buffer_refills"]=0
    produced=0
    released=0
    peak_ahead=a.window_mib*MIB
    digest=hashlib.sha256()
    first=min(peak_ahead//2,length)
    with tempfile.TemporaryDirectory(dir=out) as d,open(out/"producer.log","wb") as plog,open(out/"stdout.log","wb") as co,open(out/"stderr.log","wb") as ce,open(out/"samples.jsonl","w",buffering=1) as log:
        path=Path(d)/"stream.ndjson"
        try:
            with path.open("wb",buffering=0) as file:
                if a.input: source=a.input.open("rb")
                else:
                    producer=subprocess.Popen([sys.executable,"-Bu",str(HERE/"recover_and_link.py"),"--archive",str(a.archive.resolve()),
                        "--recovery",str(a.recovery.resolve()),"--work",str(out/"recovery"),"--suffix",str(a.suffix.resolve()),
                        "--receipt",str(out/"producer-identity.json"),"--emit"],stdout=subprocess.PIPE,stderr=plog,start_new_session=True)
                    source=producer.stdout
                with source:
                    def feed(n):
                        nonlocal produced
                        chunk=source.read(n)
                        if not chunk:raise ValueError("Unexpected producer EOF")
                        written=file.write(chunk)
                        if written!=len(chunk):raise ValueError("Short regular-file write")
                        digest.update(chunk)
                        produced+=len(chunk)
                    while produced<first:feed(min(4*MIB,first-produced))
                    proc=subprocess.Popen([*cmd,str(path)],stdout=co,stderr=ce,
                        env=dict(os.environ,LEAN_NUM_THREADS="1",MIMALLOC_GENERIC_COLLECT="1000000"))
                    inode=path.stat().st_ino
                    prev_offset=0
                    last_sample=0
                    seen=False
                    while proc.poll() is None:
                        rss=c.c_uint64(); footprint=c.c_uint64(); offset=c.c_int64()
                        rc=lib.fm_sample(proc.pid,inode,c.byref(rss),c.byref(footprint),c.byref(offset))
                        if rc:
                            if proc.poll() is None: status="process telemetry unavailable"
                            break
                        if offset.value>=0:
                            if offset.value<prev_offset:raise ValueError("Unexpected backwards seek")
                            seen=True
                            prev_offset=offset.value
                        free=shutil.disk_usage(out).free
                        measure["max_observed_file_offset"]=prev_offset
                        measure["peak_sampled_rss"]=max(measure["peak_sampled_rss"],rss.value)
                        measure["peak_sampled_footprint"]=max(measure["peak_sampled_footprint"],footprint.value)
                        measure["minimum_disk_free"]=min(measure["minimum_disk_free"],free)
                        now=time.monotonic()
                        if now-last_sample>10:
                            print(json.dumps(dict(seconds=round(now-start,2),produced=produced,offset=offset.value,
                                rss=rss.value,footprint=footprint.value,disk_free=free,released=released)),file=log);last_sample=now
                        if max(rss.value,footprint.value)>a.memory_mib*MIB:
                            status="local memory guard";break
                        if free<a.reserve_mib*MIB:
                            status="local disk guard";break
                        if not seen and produced<length and now-start>a.open_timeout and produced==first:
                            status="could not observe regular-file reader";break
                        if seen and produced<length and 0<produced-prev_offset<peak_ahead//4 and not paused:
                            proc.send_signal(signal.SIGSTOP)
                            paused=True
                            measure["buffer_refills"]+=1
                        if paused and (produced==length or produced-prev_offset>=peak_ahead//2):
                            proc.send_signal(signal.SIGCONT)
                            paused=False
                        if seen and prev_offset==produced and produced<length:
                            status="reader caught producer before complete stream";break
                        # Keep a 64-MiB safety distance behind the open file offset and reclaim in large extents.
                        remove_to=max(0,(prev_offset-64*MIB)//(64*MIB)*(64*MIB))
                        if remove_to>released:
                            if lib.fm_punch(file.fileno(),released,remove_to-released):
                                raise OSError(c.get_errno(),"Could not release consumed extents")
                            released=remove_to
                        if produced<length and produced-prev_offset<peak_ahead:feed(min(4*MIB,length-produced))
                        else:time.sleep(.10)
                    if status=="initializing":
                        status="checker exited" if proc.poll() is not None else "checker stopped before verdict"
                    if produced==length:
                        if source.read(1):raise ValueError("Excess bytes after expected input")
                        if digest.hexdigest()!=expected:raise ValueError("Whole-input digest mismatch")
                        if producer and producer.wait()!=0:raise ValueError("Unsuccessful reconstruction")
        except Exception as error:
            status=type(error).__name__+": "+str(error)
        finally:
            if proc and proc.poll() is None:
                if paused:proc.send_signal(signal.SIGCONT)
                proc.terminate()
                try:proc.wait(timeout=15)
                except subprocess.TimeoutExpired:proc.kill();proc.wait()
            if producer and producer.poll() is None:
                try:os.killpg(producer.pid,signal.SIGTERM)
                except ProcessLookupError:pass
                producer.wait()
        co.flush();ce.flush()
        text=(out/"stdout.log").read_text(errors="replace")+(out/"stderr.log").read_text(errors="replace")
    verdict=("Lean default kernel accepts the solution" in text if a.checker=="stock" else
             bool(__import__("re").search(r"con-ron: accepted [0-9]+ declarations \(--verified\)",text)))
    rawexit=proc.returncode if proc else None
    # A local diagnostic can end on a boundary of an otherwise valid prefix.
    full=(produced==length and digest.hexdigest()==expected and status=="checker exited")
    accepted=bool(full and rawexit==0 and verdict)
    measure.update(status=status,exit=rawexit,accepted=accepted,whole_input_delivered=full,
        streamed_bytes=produced,streamed_prefix_sha256=digest.hexdigest(),wall_seconds=time.monotonic()-start,
        stdout_sha256=sha(out/"stdout.log"),stderr_sha256=sha(out/"stderr.log"))
    (out/"result.json").write_text(json.dumps(measure,indent=2)+"\n")
    print(status,rawexit,accepted,produced,flush=True)
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for k in ("identity","library","binary","out"):p.add_argument("--"+k,type=Path,required=True)
    for k in ("input","archive","recovery","suffix"):p.add_argument("--"+k,type=Path)
    p.add_argument("--checker",choices=("stock","con-ron"),required=True)
    p.add_argument("--window-mib",type=int,default=768)
    p.add_argument("--memory-mib",type=int,default=8192)
    p.add_argument("--reserve-mib",type=int,default=6144)
    p.add_argument("--open-timeout",type=float,default=360)
    replay(p.parse_args())
