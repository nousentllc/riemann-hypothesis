"""Measure whether earlier background reclaim frees the stock checker from direct reclaim."""
from datetime import datetime,timezone
import json
from pathlib import Path
import time

WORK=Path('/srv/fm06-applications')
OUT=WORK/'pure-receipts/reclaim-trial.json'
SETTING=Path('/proc/sys/vm/watermark_scale_factor')
GROUP=Path('/sys/fs/cgroup/system.slice/fm06-pure-applications.service')
KEYS=('pgscan_direct','pgscan_kswapd','pgsteal_direct','pgsteal_kswapd','allocstall_normal','allocstall_movable')


def sample(pid):
    process=Path('/proc')/str(pid)
    fields=(process/'stat').read_text().rpartition(') ')[2].split()
    counters={k:int(v) for k,v in (r.split() for r in Path('/proc/vmstat').read_text().splitlines()) if k in KEYS}
    disk=sum(int(x[3])*1024 for x in (line.split() for line in Path('/proc/swaps').read_text().splitlines()[1:]) if x[1]=='file')
    return dict(utc=datetime.now(timezone.utc).isoformat(),clock=time.monotonic(),user=int(fields[11]),system=int(fields[12]),fault=int(fields[9]),disk=disk,**counters)


def stage(pid,value,period=120):
    SETTING.write_text(str(value))
    if int(SETTING.read_text())!=value:raise RuntimeError('Watermark setting readback')
    time.sleep(10)
    a=sample(pid);time.sleep(period);b=sample(pid)
    return dict(setting=value,before=a,after=b,delta={k:b[k]-a[k] for k in b if k!='utc'})


def run():
    if OUT.exists() or int(SETTING.read_text())!=10:raise RuntimeError('Expected default watermark')
    candidates=[]
    for s in (GROUP/'cgroup.procs').read_text().split():
        p=Path('/proc')/s
        if (p/'comm').read_text().strip()=='leanchecker' and (p/'cmdline').read_bytes().rstrip(b'\0').endswith(b'/three-axiom.ndjson'):candidates.append(int(s))
    if len(candidates)!=1:raise RuntimeError('Expected active primary checker')
    pid=candidates[0]
    stages=[]
    choice=10
    why='Insufficient completed intervals'
    try:
        for v in (10,50,10):
            stages.append(stage(pid,v))
        a,b,c=[s['delta'] for s in stages]
        rate=lambda s:s['user']/s['clock']
        if rate(b)>max(rate(a),rate(c))+2.5 and b['pgsteal_direct']<min(a['pgsteal_direct'],c['pgsteal_direct']) and not b['disk']:
            choice=50
            why='Higher user CPU rate by over 2.5 percentage points against both adjacent controls, fewer directly reclaimed pages, zero disk-swap growth'
        else:why='Candidate failed the prespecified joint improvement criterion'
    finally:
        SETTING.write_text(str(choice))
        record=dict(utc=datetime.now(timezone.utc).isoformat(),settings=[10,50,10],warmup_seconds=10,interval_seconds=120,
                    pid=pid,observations=stages,selected=choice,disposition=why)
        part=OUT.with_suffix('.tmp');part.write_text(json.dumps(record,indent=2)+'\n');part.replace(OUT)


if __name__=='__main__':
    run()
