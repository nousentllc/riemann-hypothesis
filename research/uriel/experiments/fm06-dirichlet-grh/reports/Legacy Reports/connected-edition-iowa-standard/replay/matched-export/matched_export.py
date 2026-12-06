"""Compare two exporters on one compiled provider root, then replay both with one checker on macOS."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import time

MODULE="Development.AbelianVarietyTheory.PublishedTheorems.Divisors₂.GrothendieckDeformation"
ROOT="GlobalTheory.Published.GrothendieckDeformation.grothendieckMessing"

def sha(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()

def run(a):
    dst=a.output.resolve()
    dst.mkdir(exist_ok=True)
    obj=a.overlay.joinpath(*MODULE.split('.')).with_suffix('.olean')
    env=dict(os.environ,LEAN_NUM_THREADS='1',MIMALLOC_GENERIC_COLLECT='1000000')
    env['LEAN_PATH']=str(a.overlay.resolve())+os.pathsep+env['LEAN_PATH']
    res=dict(module=MODULE,root=ROOT,owner_object_sha256=sha(obj),system=platform.system(),architecture=platform.machine(),
             stock_sha256=sha(a.stock),exporter_source_revision='15f6055e299ad5b89345e533cc2192f4cc00f659',stages=[])
    def save():
        t=dst/'result.tmp'
        t.write_text(json.dumps(res,indent=2)+'\n')
        t.replace(dst/'result.json')
    for label,exe in [('standalone',a.old),('bundled',a.new)]:
        proof=dst/(label+'.ndjson')
        start=time.monotonic()
        with proof.open('wb') as out,(dst/(label+'-export.err')).open('wb') as err:
            r=subprocess.run([exe,MODULE,'--',ROOT],env=env,stdout=out,stderr=err)
        s=dict(stage='export',label=label,program_sha256=sha(exe),exit=r.returncode,seconds=time.monotonic()-start)
        res['stages'].append(s);save()
        if r.returncode:raise ValueError(s)
        s.update(bytes=proof.stat().st_size,sha256=sha(proof));save()
    for label in ('standalone','bundled'):
        proof=dst/(label+'.ndjson');start=time.monotonic()
        with (dst/(label+'.stdout')).open('wb') as out,(dst/(label+'.stderr')).open('wb') as err:
            proc=subprocess.Popen([a.stock,'--from-export',proof],env=env,stdout=out,stderr=err)
            _,st,u=os.wait4(proc.pid,0);proc.returncode=os.waitstatus_to_exitcode(st)
        accepted=proc.returncode==0 and (dst/(label+'.stdout')).read_text().splitlines().count('Lean default kernel accepts the solution')==1
        res['stages'].append(dict(stage='check',label=label,exit=proc.returncode,accepted=accepted,wall_seconds=time.monotonic()-start,
            rss_bytes=u.ru_maxrss,major_faults=u.ru_majflt,user_seconds=u.ru_utime,system_seconds=u.ru_stime,post_sha256=sha(proof)))
        save()
        if not accepted:raise ValueError(label)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    for n in ('overlay','old','new','stock','output'):p.add_argument('--'+n,type=Path,required=True)
    args=p.parse_args()
    if platform.system()!='Darwin':raise SystemExit('RSS conversion in this driver is for Darwin')
    run(args)
