"""Build the results only after validating checker dispositions and axiom readbacks."""
import csv
import hashlib
import json
from fractions import Fraction
from pathlib import Path
import re

def digest(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def read(stem):return json.loads(Path(stem+'.json').read_text())
def write(stem,v):Path(stem+'.json').write_text(json.dumps(v,indent=2)+'\n')

def main():
    from assemble import ROOTS
    standard=['propext','Classical.choice','Quot.sound']
    log=Path('Closed13.log').read_text()
    for name in ROOTS:
        assert f"'FM06.C13.{name}' depends on axioms: [{', '.join(standard)}]" in log
    exports={}
    for prefix,exit_code in [('closed',0),('app',2)]:
        f=Path(prefix+'-export.log')
        a,b=read(prefix+'-conron'),read(prefix+'-leanchecker')
        msg=Path(prefix+'-conron.log').read_text()
        assert read(prefix+'-export')['exit']==0 and a['exit']==exit_code and b['exit']==0
        assert 'Lean default kernel accepts the solution' in Path(prefix+'-leanchecker.log').read_text()
        count=re.search(r'accepted (\d+) declarations \(--verified\)',msg)
        refusal=re.search(r'declined: non-standard axiom \[at axiom LLS\.chunk2_ok_(\d+)\._native\.native_decide\.ax_1_1, fold position \d+\]',msg)
        assert count if exit_code==0 else refusal and int(refusal[1])<12
        exports[prefix]=dict(bytes=f.stat().st_size,sha256=digest(f),conron_records=int(count[1]) if count else None,
                             conron_exit=exit_code,leanchecker_exit=0,conron_wall_seconds=a['wall_seconds'],
                             leanchecker_wall_seconds=b['wall_seconds'],conron_cpu_seconds=a['cpu_seconds_including_path_lookup'],
                             leanchecker_cpu_seconds=b['cpu_seconds_including_path_lookup'])
        if refusal:exports[prefix]['conron_diagnostic']=refusal[0]
    for row in read('axiom-delta').values():
        assert sorted(row['retained'])==sorted(standard+[f'LLS.chunk2_ok_{i}._native.native_decide.ax_1_1' for i in range(12)])
        assert row['added']==[] and row['removed_since_parent']==['LLS.chunk2_ok_13._native.native_decide.ax_1_1']
    rows=list(csv.DictReader(Path('rows.csv').open()))
    assert len(rows)==836 and all(int(r['row'])==i for i,r in enumerate(rows))
    assert int(rows[0]['a'])==2**27 and int(rows[-1]['b'])==2**100 and all(r['b']==s['a'] for r,s in zip(rows,rows[1:]))
    assert all(Fraction(r['lower_margin'])>0 for r in rows) and rows[0]['b']=='139686483'
    ces_counts=[sum(int(r['x'])<705 for r in rows),sum(705<=int(r['x'])<2000 for r in rows),sum(int(r['x'])>=2000 for r in rows)]
    with Path('run-inventory.csv').open('w',newline='') as f:
        out=csv.writer(f,lineterminator='\n')
        out.writerow(['run','exit','wall_seconds','cpu_seconds_including_path_lookup','max_rss_bytes','argv','receipt_sha256','log_sha256'])
        for p in sorted(Path('.').rglob('*.json')):
            obj=json.loads(p.read_text())
            if isinstance(obj,dict) and {'command','exit','wall_seconds'}<=obj.keys():
                out.writerow([str(p.with_suffix('')),obj['exit'],obj['wall_seconds'],obj['cpu_seconds_including_path_lookup'],obj['max_rss_bytes'],json.dumps(obj['command']),digest(p),digest(p.with_suffix('.log'))])
    with Path('proof-sizes.csv').open('w',newline='') as f:
        out=csv.writer(f,lineterminator='\n');out.writerow(['module','source_bytes','source_sha256','olean_bytes','olean_sha256'])
        for obj in sorted(Path('.').glob('*.olean')):
            src=obj.with_suffix('.lean');out.writerow([src.stem,src.stat().st_size,digest(src),obj.stat().st_size,digest(obj)])
    write('results',dict(parent_commit='ef6a4663200c9789c703d1c906e7d4632c9a5bc1',LLS_commit=read('preflight')['LLS_commit'],
        standard_axioms=standard,closed_roots=ROOTS,original_blocks=835,uniform_blocks_after_split=836,
        original_suffix_blocks=834,first_block=[2**27,142606336],split_at=139686483,first_uniform_failure_after_split=139686484,
        range=[2**27,2**100],cutoff_counts=ces_counts,smallest_lower_margin=str(min(Fraction(r['lower_margin']) for r in rows)),
        original_divisor_budget=read('divisor-budget'),exports=exports,original_native_axioms=15,previous_local_native_axioms=13,
        local_conditional_native_axioms=12,newly_removed_chunk=13,api_calls=0,paid_compute_usd='0.00'))
if __name__=='__main__':main()
