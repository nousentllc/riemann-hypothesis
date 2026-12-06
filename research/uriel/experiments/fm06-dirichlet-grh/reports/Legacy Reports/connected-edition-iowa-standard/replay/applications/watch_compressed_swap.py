"""Protect the existing checker from an arbitrary logical swap ceiling while compression is effective."""
from datetime import datetime,timezone
import json
from pathlib import Path
import subprocess
import sys
import time

WORK=Path('/srv/fm06-applications')
REC=WORK/'pure-receipts'
GIB=1<<30


def devices():
    values={}
    for p in sorted(Path('/sys/block').glob('zram[0-9]*')):
        stats=list(map(int,(p/'mm_stat').read_text().split()))
        values[p.name]=dict(original_bytes=stats[0],physical_bytes=stats[2],logical_capacity=int((p/'disksize').read_text()))
    return values


def activate():
    index=int(Path('/sys/class/zram-control/hot_add').read_text())
    if index!=1:raise RuntimeError('Unexpected compressed device index')
    path=Path('/sys/block/zram1')
    if int((path/'disksize').read_text())!=0:raise RuntimeError('Second device already in use')
    if 'zstd' not in (path/'comp_algorithm').read_text():raise RuntimeError('zstd unavailable')
    (path/'comp_algorithm').write_text('zstd')
    (path/'disksize').write_text(str(96*GIB))
    for _ in range(30):
        if Path('/dev/zram1').exists():break
        time.sleep(.1)
    subprocess.run(['/usr/sbin/mkswap','/dev/zram1'],check=True,stdout=subprocess.DEVNULL)
    subprocess.run(['/usr/sbin/swapon','-p','90','/dev/zram1'],check=True)


def sample():
    now=datetime.now(timezone.utc).isoformat()
    dev=devices()
    disk=sum(int(x[3])*1024 for x in (line.split() for line in Path('/proc/swaps').read_text().splitlines()[1:]) if x[1]=='file')
    avail=next(int(s.split()[1])*1024 for s in Path('/proc/meminfo').read_text().splitlines() if s.startswith('MemAvailable:'))
    return dict(utc=now,devices=dev,disk_swap_bytes=disk,available_bytes=avail)


def main():
    if not (REC/'pure-stock-started.json').exists() or not (REC/'pure-conron-verdict.json').exists():raise RuntimeError('No established pure stock experiment')
    parked=json.loads((WORK/'comparison-park.json').read_text())['samples'][-1]
    initial=sample()
    if set(initial['devices']) not in ({'zram0'},{'zram0','zram1'}):raise RuntimeError('Unexpected initial devices')
    while not (REC/'pure-stock-verdict.json').exists():
        values=sample(); z=values['devices']['zram0']
        retired=(WORK/'comparison-retired.json').is_file()
        additional=z['original_bytes']-(0 if retired else parked['zram_orig_bytes'])
        physical=z['physical_bytes']-(0 if retired else parked['zram_physical_bytes'])
        if (len(values['devices'])==1 and z['original_bytes']>=100*GIB and
            additional>=50*GIB and physical>0 and additional>=2*physical):
            activate()
            event=dict(method='second compressed swap device on the same VM',before=values,after=sample(),
                       priority=90,algorithm='zstd',incremental_ratio=additional/physical)
            temp=REC/'zram-extension.tmp'
            temp.write_text(json.dumps(event,indent=2)+'\n'); temp.replace(REC/'zram-extension.json')
            values=event['after']
        print(json.dumps(values),flush=True)
        time.sleep(20)


if __name__=='__main__':
    main()
