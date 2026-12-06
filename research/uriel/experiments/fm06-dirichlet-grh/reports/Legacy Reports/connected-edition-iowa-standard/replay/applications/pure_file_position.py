"""Observe the exact input descriptor without treating the byte frontier as kernel progress."""
import json
from datetime import datetime,timezone
import os
from pathlib import Path
import time

WORK=Path('/srv/fm06-applications')
GROUP=Path('/sys/fs/cgroup/system.slice/fm06-pure-applications.service')
STREAM=WORK/'three-axiom.ndjson'


def observe():
    expected=STREAM.stat()
    for key in (GROUP/'cgroup.procs').read_text().split():
        proc=Path('/proc')/key
        try:
            if (proc/'comm').read_text().strip()!='leanchecker':continue
            argv=(proc/'cmdline').read_bytes().rstrip(b'\0').split(b'\0')
            if argv[-2:]!=[b'--from-export',os.fsencode(STREAM)]:continue
            positions=[]
            descriptors=list((proc/'fd').iterdir())
            for descriptor in descriptors:
                try:
                    stat=descriptor.stat()
                    if (stat.st_dev,stat.st_ino)!=(expected.st_dev,expected.st_ino):continue
                    info=(proc/'fdinfo'/descriptor.name).read_text().splitlines()
                    positions.extend(int(l.split()[1]) for l in info if l.startswith('pos:'))
                except FileNotFoundError:
                    continue
            fields=(proc/'stat').read_text().rpartition(') ')[2].split()
            return dict(pid=int(key),start_ticks=int(fields[19]),ticks_per_second=os.sysconf('SC_CLK_TCK'),
                        cpu_ticks=int(fields[11])+int(fields[12]),positions=positions,open_descriptors=len(descriptors),
                        bytes=expected.st_size,major_faults=int(fields[9]),state=fields[0])
        except (ProcessLookupError,FileNotFoundError):
            continue
    return {}


if __name__=='__main__':
    while not (WORK/'pure-receipts/pure-stock-verdict.json').is_file():
        print(json.dumps(dict(utc=datetime.now(timezone.utc).isoformat(),**observe())),flush=True)
        time.sleep(60)
