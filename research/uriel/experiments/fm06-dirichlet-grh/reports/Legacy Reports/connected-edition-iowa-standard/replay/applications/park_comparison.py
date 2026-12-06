"""Page the already suspended historical comparison into compressed RAM before the priority check."""
from datetime import datetime,timezone
import json
from pathlib import Path
import time

WORK=Path('/srv/fm06-applications')
CG=Path('/sys/fs/cgroup/system.slice/fm06-applications-v3.service')
GIB=1<<30


def reading():
    entries={p[0]:int(p[3])*1024 for p in (line.split() for line in Path('/proc/swaps').read_text().splitlines()[1:])}
    mm=[int(v) for v in Path('/sys/block/zram0/mm_stat').read_text().split()]
    return dict(utc=datetime.now(timezone.utc).isoformat(),cgroup_bytes=int((CG/'memory.current').read_text()),
                cgroup_swap_bytes=int((CG/'memory.swap.current').read_text()),disk_used_bytes=sum(v for k,v in entries.items() if k!='/dev/zram0'),
                zram_orig_bytes=mm[0],zram_physical_bytes=mm[2])


def main():
    receipt=WORK/'comparison-park.json'
    if receipt.exists():raise ValueError('Existing parking receipt')
    paused=[]
    for pid in (CG/'cgroup.procs').read_text().split():
        proc=Path('/proc')/pid
        if (proc/'comm').read_text().strip()!='leanchecker':continue
        if (proc/'cmdline').read_bytes().rstrip(b'\0').split(b'\0')[-1]!=b'/srv/fm06-applications/applications.ndjson':
            raise ValueError('Unexpected checker input')
        if not (proc/'stat').read_text().rpartition(') ')[2].startswith('T '):raise ValueError('Historical checker is not suspended')
        paused.append(int(pid))
    if len(paused)!=1:raise ValueError('Unexpected number of paused workers')
    samples=[reading()]
    errors=[]
    for _ in range(9):
        current=samples[-1]
        if current['disk_used_bytes'] or current['cgroup_bytes']<4*GIB or current['zram_orig_bytes']>50*GIB:break
        if current['zram_orig_bytes']>GIB and current['zram_physical_bytes']>.85*current['zram_orig_bytes']:break
        try:
            (CG/'memory.reclaim').write_text('4G swappiness=200\n')
        except OSError as error:
            errors.append(dict(errno=error.errno,detail=str(error)))
        time.sleep(.75)
        after=reading()
        samples.append(after)
        if current['cgroup_bytes']-after['cgroup_bytes']<64*(1<<20):break
    temp=receipt.with_suffix('.tmp')
    temp.write_text(json.dumps(dict(pid=paused[0],mechanism='cgroup memory.reclaim of paused comparison, 4 GiB requests',
                                   samples=samples,errors=errors),indent=2)+'\n')
    temp.replace(receipt)


if __name__=='__main__':
    main()
