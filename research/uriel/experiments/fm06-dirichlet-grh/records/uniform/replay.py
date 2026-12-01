"""Rebuild the W03 uniform block in a fresh work directory using pinned local inputs."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--work',type=Path,required=True,help='New scratch directory')
    ap.add_argument('--bin',type=Path,required=True)
    ap.add_argument('--lls',type=Path,required=True)
    args=ap.parse_args()
    here=Path(__file__).resolve().parent
    records=here.parent
    dst=args.work.resolve()
    binary,source=args.bin.resolve(strict=True),args.lls.resolve(strict=True)
    env=dict(os.environ,FM06_LEAN_BIN=str(binary),FM06_LLS_CHECKOUT=str(source))
    run=lambda *arguments: subprocess.run([sys.executable,*map(str,arguments)],cwd=dst,env=env,check=True)
    dst.mkdir(parents=True,exist_ok=False)
    for name in ('check.py','select_block.py','render.py','run_primary.py','verify_pins.py','audit_selection.py','Margins.lean','ScanRows.lean','ObserveUniform.lean','ScanPinned.lean','UniformTools.lean','Interval.lean'):
        shutil.copy2(here/name,dst/name)
    shutil.copy2(records/'analytic/BoundedTable.lean',dst/'BoundedTable.lean')
    run('verify_pins.py','--bin',binary,'--lls',source,'--records',records)
    with (dst/'target.json').open('wb') as out:
        subprocess.run([sys.executable,'select_block.py',str(records/'baseline/evidence/finite-range-manifest.json'),'--out','scan.csv'],cwd=dst,env=env,stdout=out,check=True)
    assert (dst/'scan.csv').read_bytes()==(here/'scan.csv').read_bytes()
    run('check.py','pinned-scan','1800','lean','ScanPinned.lean')
    assert (dst/'pinned-scan.log').read_bytes()==(here/'pinned-scan.log').read_bytes()
    run('check.py','observe','120','lean','ObserveUniform.lean')
    run('check.py','scan-rows','1800','lean','ScanRows.lean')
    run('check.py','margins','120','lean','Margins.lean')
    run('audit_selection.py')
    run('render.py','observe.log','113570441')
    for name in ('Table688.lean','Block113570441.lean'):
        assert (dst/name).read_bytes()==(here/name).read_bytes(),name
    for module,limit in [('BoundedTable',180),('UniformTools',90),('Table688',1200)]:
        run('check.py','build-'+module,limit,'lean','-o',module+'.olean',module+'.lean')
    run('run_primary.py')


if __name__=='__main__':
    main()
