"""Regenerate and rebuild the chunk investigation, including both export-checker modes."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--bin',type=Path,required=True)
    p.add_argument('--lls',type=Path,required=True)
    p.add_argument('--work',type=Path,required=True,help='A new directory for all generated files')
    args=p.parse_args()
    here=Path(__file__).resolve().parent; rec=here.parent; dst=args.work.resolve()
    binary=args.bin.resolve(strict=True);lls=args.lls.resolve(strict=True)
    env=dict(os.environ,FM06_LEAN_BIN=str(binary),FM06_LLS_CHECKOUT=str(lls))
    def step(script,*params):
        subprocess.run([sys.executable,script,*map(str,params)],cwd=dst,env=env,check=True)
    def lean(mod,lim):
        step('check.py','rebuild-'+mod,str(lim),'lean','-o',mod+'.olean',mod+'.lean')
    dst.mkdir(parents=True,exist_ok=False)
    for f in here.glob('*.py'):shutil.copy2(f,dst/f.name)
    inputs=['UniformTools','ScanPinned','ScanRows','ChunkScan','EnvelopeScan','FastLogs','FamilyTools','ChunkTools',
            'EightFactors','CapBridge','BudgetBridge','WeightTable','Application']
    for mod in inputs:shutil.copy2(here/(mod+'.lean'),dst/(mod+'.lean'))
    shutil.copy2(rec/'analytic/BoundedTable.lean',dst/'BoundedTable.lean')
    shutil.copy2(rec/'baseline/lean/CertificateInterface.lean',dst/'CertificateInterfaceLocal.lean')
    step('verify_pins.py','--bin',binary,'--lls',lls,'--records',rec)
    step('check.py','chunk-scan','240','lean','ChunkScan.lean')
    step('check.py','envelope-scan','1000','lean','EnvelopeScan.lean')
    step('audit_envelope.py');step('generate_chunk.py');step('generate_families.py');step('generate_budgets.py')
    generated=[f for f in dst.glob('*.lean') if f.stem not in inputs+['BoundedTable','CertificateInterfaceLocal']]
    for f in generated:assert f.read_bytes()==(here/f.name).read_bytes(),f.name
    for name in ['chunk-plan.json','envelope-audit.json','envelope.csv']:
        assert (dst/name).read_bytes()==(here/name).read_bytes(),name
    for mod in ['BoundedTable','UniformTools','FastLogs','FastPrimeTable','ChunkTools','FamilyTools','EndpointBits']:
        lean(mod,900)
    step('build_modules.py','Ces','--first','649','--last','700','--jobs','2')
    lean('AllFamilies',1800);step('check_progress.py')
    for mod in ['EightFactors','CapBridge','BudgetBridge','WeightTable','WeightData','RemainderBits']:
        lean(mod,600)
    step('build_budgets.py');step('check_full.py')
    lean('CertificateInterfaceLocal',600);step('check_application.py')


if __name__=='__main__':main()
