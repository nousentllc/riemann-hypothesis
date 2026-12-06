"""Retire only the explicitly approved, suspended historical checker and measure memory released."""
from datetime import datetime,timezone
import json
import os
from pathlib import Path
import signal
import time

WORK=Path('/srv/fm06-applications')
GROUP=Path('/sys/fs/cgroup/system.slice/fm06-applications-v3.service')


def snapshot():
    stats=[int(s) for s in Path('/sys/block/zram0/mm_stat').read_text().split()]
    return dict(utc=datetime.now(timezone.utc).isoformat(),group_bytes=int((GROUP/'memory.current').read_text()) if GROUP.exists() else None,
                group_swap_bytes=int((GROUP/'memory.swap.current').read_text()) if GROUP.exists() else None,
                zram_original=stats[0],zram_physical=stats[2])


def main():
    output=WORK/'comparison-retired.json'
    if output.exists():raise RuntimeError('Existing decision receipt')
    retained=json.loads((WORK/'comparison-park.json').read_text())
    pid=retained['pid']
    proc=Path('/proc')/str(pid)
    fd=os.pidfd_open(pid)
    try:
        arguments=(proc/'cmdline').read_bytes().rstrip(b'\0').split(b'\0')
        if arguments[-2:]!=[b'--from-export',b'/srv/fm06-applications/applications.ndjson']:raise ValueError('Wrong input')
        if str(pid) not in (GROUP/'cgroup.procs').read_text().split():raise ValueError('Wrong unit')
        fields=(proc/'stat').read_text().rpartition(') ')[2].split()
        if fields[0]!='T':raise ValueError('Expected a suspended worker')
        before=snapshot()
        signal.pidfd_send_signal(fd,signal.SIGTERM)
        signal.pidfd_send_signal(fd,signal.SIGCONT)
        for _ in range(180):
            if not proc.exists():break
            time.sleep(.25)
        if proc.exists():raise RuntimeError('Secondary process has not exited')
        result=dict(utc=datetime.now(timezone.utc).isoformat(),pid=pid,signals=['SIGTERM','SIGCONT'],
            target='applications.ndjson',cpu_seconds_before=(int(fields[11])+int(fields[12]))/os.sysconf('SC_CLK_TCK'),
            reason='Operator chose to prioritize the separate three-axiom application replay.',before=before,after=snapshot())
        tmp=output.with_suffix('.tmp')
        tmp.write_text(json.dumps(result,indent=2)+'\n');tmp.replace(output)
    finally:
        os.close(fd)


if __name__=='__main__':
    main()
