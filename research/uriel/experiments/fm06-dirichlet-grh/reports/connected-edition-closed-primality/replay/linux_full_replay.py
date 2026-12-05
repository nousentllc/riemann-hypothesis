"""Replay the identified regular file on an existing Linux host; record THP exposure without changing policy."""
import argparse
from datetime import datetime,timezone
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import resource
import subprocess
import time

THP=Path('/sys/kernel/mm/transparent_hugepage')
def utc():return datetime.now(timezone.utc).isoformat()
def sha(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def read(p):
    try:return p.read_text().strip()
    except (OSError,UnicodeError):return None
def subset(path,keys):
    raw=read(path)
    if raw is None:return None
    parts=[s.split(':',1) for s in raw.splitlines() if ':' in s]
    return {k:v.strip() for k,v in parts if k in keys}
def write(p,obj):
    tmp=p.with_name(p.name+'.pending')
    tmp.write_text(json.dumps(obj,indent=2)+'\n');tmp.replace(p)
def main(a):
    if platform.system()!='Linux':raise SystemExit('This recorder requires Linux /proc and /sys.')
    ident=json.loads(a.identity.read_text());proof=a.proof.resolve()
    if proof.stat().st_size!=ident['bytes'] or sha(proof)!=ident['sha256']:raise ValueError('Input identity mismatch')
    out=a.output
    out.mkdir(parents=True,exist_ok=False)
    host={'utc':utc(),'kernel':platform.release(),'architecture':platform.machine(),'logical_cpus':os.cpu_count(),'page_size_bytes':os.sysconf('SC_PAGESIZE'),
          'fd_limits':resource.getrlimit(resource.RLIMIT_NOFILE),'thp_enabled':read(THP/'enabled'),'thp_defrag':read(THP/'defrag'),
          'per_size_policies':{p.parent.name:read(p) for p in THP.glob('hugepages-*/enabled')},
          'meminfo':subset(Path('/proc/meminfo'),{'MemTotal','MemAvailable','SwapTotal','SwapFree','AnonHugePages','Hugepagesize'})}
    write(out/'host.json',host)
    env=dict(os.environ,MIMALLOC_GENERIC_COLLECT='1000000',LEAN_NUM_THREADS='1')
    for checker,binpath,flags in [('con-ron',a.conron,['--verified','--jobs=1']),('stock',a.stock,['--from-export'])]:
        write(out/(checker+'-start.json'),dict(utc=utc(),input_sha256=ident['sha256'],binary_sha256=sha(binpath),
              flags=flags,MIMALLOC_GENERIC_COLLECT=env['MIMALLOC_GENERIC_COLLECT'],LEAN_NUM_THREADS='1'))
        start=time.monotonic()
        with (out/(checker+'.stdout')).open('wb') as stdout,(out/(checker+'.stderr')).open('wb') as stderr,(out/(checker+'.jsonl')).open('w',buffering=1) as samples:
            with subprocess.Popen([binpath.resolve(),*flags,proof],stdout=stdout,stderr=stderr,env=env) as proc:
                procdir=Path('/proc')/str(proc.pid)
                while True:
                    child,status,u=os.wait4(proc.pid,os.WNOHANG)
                    if child:
                        proc.returncode=os.waitstatus_to_exitcode(status);break
                    smaps=subset(procdir/'smaps_rollup',{'Rss','Pss','AnonHugePages','Swap','SwapPss','Anonymous'})
                    statusinfo=subset(procdir/'status',{'Threads','VmHWM','VmRSS','VmSwap','THP_enabled','HugetlbPages'})
                    group=read(procdir/'cgroup')
                    rel=next((l[3:] for l in (group or '').splitlines() if l.startswith('0::')),None)
                    cgroup={}
                    if rel is not None:
                        base=Path('/sys/fs/cgroup')/rel.lstrip('/')
                        cgroup={k:read(base/k) for k in ('memory.current','memory.peak','memory.high','memory.max','memory.events','memory.swap.current','memory.pressure')}
                    fd_count=None
                    input_position=None
                    try:
                        fds=list((procdir/'fd').iterdir());fd_count=len(fds)
                        for fd in fds:
                            try:
                                if os.readlink(fd)==str(proof):
                                    fields=subset(procdir/'fdinfo'/fd.name,{'pos'})
                                    if fields and 'pos' in fields:input_position=int(fields['pos'])
                            except OSError:pass
                    except OSError:pass
                    fs=os.statvfs(out)
                    row=dict(seconds=time.monotonic()-start,open_files=fd_count,input_offset=input_position,process=statusinfo,smaps_rollup=smaps,cgroup=cgroup,
                             host=subset(Path('/proc/meminfo'),{'MemAvailable','SwapFree','AnonHugePages'}),
                             host_pressure=read(Path('/proc/pressure/memory')),disk_free_bytes=fs.f_bavail*fs.f_frsize)
                    print(json.dumps(row),file=samples)
                    time.sleep(a.interval)
        checker_seconds=time.monotonic()-start
        raw=(out/(checker+'.stdout')).read_text(errors='replace')+(out/(checker+'.stderr')).read_text(errors='replace')
        marker=('Lean default kernel accepts the solution' in raw if checker=='stock' else bool(re.search(r'con-ron: accepted [0-9]+ declarations \(--verified\)',raw)))
        post_start=time.monotonic();after=sha(proof)
        write(out/(checker+'-result.json'),dict(utc=utc(),accepted=proc.returncode==0 and marker and after==ident['sha256'],
            exit=proc.returncode,input_sha256=ident['sha256'],postcheck_sha256=after,wall_seconds=checker_seconds,postcheck_seconds=time.monotonic()-post_start,
            peak_rss_kib=u.ru_maxrss,major_faults=u.ru_majflt,minor_faults=u.ru_minflt,user_seconds=u.ru_utime,system_seconds=u.ru_stime))
        if after!=ident['sha256']:raise ValueError('Proof changed during replay')
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for k in ('proof','identity','conron','stock','output'):p.add_argument('--'+k,required=True,type=Path)
    p.add_argument('--interval',default=10,type=float)
    a=p.parse_args()
    if a.interval<=0:raise SystemExit('Interval must be positive')
    main(a)
