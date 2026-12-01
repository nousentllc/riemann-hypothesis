"""Compile original schedules from their generated cutoff-family certificates."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import subprocess
import sys


def compile_module(path):
    module=path.stem
    object_file=path.with_suffix('.olean')
    receipt=path.with_suffix('.json')
    if object_file.is_file() and receipt.is_file() and object_file.stat().st_mtime_ns>=path.stat().st_mtime_ns:
        r=json.loads(receipt.read_text())
        if r['exit']==0 and r['command']==['lean','-o',object_file.name,path.name]:
            return
    subprocess.run([sys.executable,'check.py',module,'4800','lean','-o',object_file.name,path.name],check=True)


def family_imports(schedule):
    return [Path(name+'.lean') for name in re.findall(r'^import (CertifiedFamily\d+_\d+)$',schedule.read_text(),re.M)]


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('chunks',type=int,nargs='+')
    ap.add_argument('--workers',type=int,default=1)
    a=ap.parse_args()
    schedules=[Path(f'LowerClosed{i}.lean') for i in a.chunks]
    for d in ['CaseSieve','FamilyRows','FastLift']:
        compile_module(Path(d+'.lean'))
    for i in a.chunks:
        compile_module(Path(f'LowerLift{i}.lean'))
    with ThreadPoolExecutor(max_workers=a.workers) as pool:
        for schedule in schedules:
            families=family_imports(schedule)
            assert families
            list(pool.map(compile_module,families))
            compile_module(schedule)
            print(f'Accepted {schedule.stem}',flush=True)


if __name__=='__main__':
    main()
