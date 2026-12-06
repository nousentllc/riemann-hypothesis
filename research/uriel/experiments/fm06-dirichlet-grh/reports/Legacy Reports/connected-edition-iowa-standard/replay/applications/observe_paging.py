"""Attribute cgroup block I/O to Linux block devices and measure user versus system CPU."""
from datetime import datetime,timezone
import json
import os
from pathlib import Path
import time

WORK=Path('/srv/fm06-applications')
GROUP=Path('/sys/fs/cgroup/system.slice/fm06-pure-applications.service')


def read_io():
    data={}
    for row in (GROUP/'io.stat').read_text().splitlines():
        dev,*counters=row.split()
        fields=dict(pair.split('=',1) for pair in counters)
        path=Path('/sys/dev/block')/dev
        label=path.resolve(strict=True).name
        data[label]={key:int(value) for key,value in fields.items()}
    return data


def sample():
    for pid in (GROUP/'cgroup.procs').read_text().split():
        proc=Path('/proc')/pid
        if (proc/'comm').read_text().strip()!='leanchecker':continue
        if (proc/'cmdline').read_bytes().rstrip(b'\0').split(b'\0')[-1]!=b'/srv/fm06-applications/three-axiom.ndjson':continue
        fields=(proc/'stat').read_text().rpartition(') ')[2].split()
        pressure={line.split()[0]:dict(x.split('=',1) for x in line.split()[1:]) for line in (GROUP/'memory.pressure').read_text().splitlines()}
        return dict(utc=datetime.now(timezone.utc).isoformat(),pid=int(pid),ticks_per_second=os.sysconf('SC_CLK_TCK'),
                    user_ticks=int(fields[11]),system_ticks=int(fields[12]),major_faults=int(fields[9]),
                    io=read_io(),pressure=pressure)
    return None


if __name__=='__main__':
    while not (WORK/'pure-receipts/pure-stock-verdict.json').is_file():
        try:
            r=sample()
            if r:print(json.dumps(r,separators=(',',':')),flush=True)
        except (FileNotFoundError,ProcessLookupError):
            pass
        time.sleep(30)
