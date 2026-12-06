"""Verify both companion notes; --full additionally recompiles the C++ table."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parent
CHECKS = ROOT / 'manuscript' / 'evidence' / 'bach-companions'


def output(args, cwd=CHECKS):
    return subprocess.check_output([sys.executable,'-B',*map(str,args)],cwd=cwd)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--full',action='store_true')
    args=parser.parse_args()
    manifest=(ROOT/'SHA256SUMS').read_text().splitlines()
    for line in manifest:
        expected,relative=line.split('  ',1)
        path=Path(relative)
        if path.is_absolute() or '..' in path.parts:
            raise ValueError('Invalid path in manifest')
        if hashlib.sha256((ROOT/path).read_bytes()).hexdigest()!=expected:
            raise ValueError('Digest mismatch: '+relative)
    for script,name in [('check_finite.py','finite.json'), ('check_margins.py','arb-paired.json')]:
        if json.loads(output([script,'bach-inputs.zip']))!=json.loads((CHECKS/name).read_text()):
            raise ValueError('Numerical replay differs: '+name)
    if output(['render_arb_table.py','arb-paired.json'])!=(ROOT/'companions/cert_table.tex').read_bytes():
        raise ValueError('Printed certificate table differs')
    with tempfile.TemporaryDirectory() as td:
        temp=Path(td)
        for name in ['check_printed.py','printed.csv']:
            shutil.copy2(CHECKS/name,temp/name)
        output(['check_printed.py'],temp)
        if (temp/'printed-check.csv').read_bytes()!=(CHECKS/'printed-check.csv').read_bytes():
            raise ValueError('Different subgroup index before or after a printed threshold')
    result=dict(manifest_entries=len(manifest),arb_intervals=18,parity_margins=36,smith_rows=23,
                printed_table_matches=True)
    if args.full:
        fresh=json.loads(output(['compare_table.py','bach-inputs.zip']))
        if fresh!=json.loads((CHECKS/'full-table-replay.json').read_text()):
            raise ValueError('Different finite table replay')
        result['independent_table']=fresh
    print(json.dumps(result,indent=2))


if __name__=='__main__':
    main()
