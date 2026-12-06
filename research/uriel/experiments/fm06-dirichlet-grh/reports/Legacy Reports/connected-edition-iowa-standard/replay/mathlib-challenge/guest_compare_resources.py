"""Print one sample for the comparison service on its Linux verification host."""

from pathlib import Path
import os,json,time,shutil
from datetime import datetime,timezone
base=Path('/sys/fs/cgroup/system.slice/fm06-bounds-compare.service')
def mem(p):
    return {line.split(':')[0]:int(line.split()[1])*1024 for line in p.read_text().splitlines() if line.startswith(('MemAvailable:','MemTotal:','SwapTotal:','SwapFree:','VmRSS:','VmSwap:','VmHWM:'))}
rows=[]
for identifier in (base/'cgroup.procs').read_text().split() if base.exists() else []:
    p=Path('/proc')/identifier
    try:
        comm=(p/'comm').read_text().strip()
        if comm not in ('con-ron-source','python3','zstd'):continue
        stat=(p/'stat').read_text().split()
        row=dict(process=comm,cpu_user_ticks=int(stat[13]),cpu_system_ticks=int(stat[14]),major_faults=int(stat[11]),fd_count=len(list((p/'fd').iterdir())),memory=mem(p/'status'))
        line=next(x for x in (p/'limits').read_text().splitlines() if x.startswith('Max open files'))
        row['open_file_soft'],row['open_file_hard']=line.split()[3:5]
        rows.append(row)
    except (FileNotFoundError,ProcessLookupError):pass
print(json.dumps(dict(utc=datetime.now(timezone.utc).isoformat(),cpu_clock_hz=os.sysconf('SC_CLK_TCK'),host=mem(Path('/proc/meminfo')),disk_free=shutil.disk_usage('/srv/fm06-applications').free,workers=rows)))
