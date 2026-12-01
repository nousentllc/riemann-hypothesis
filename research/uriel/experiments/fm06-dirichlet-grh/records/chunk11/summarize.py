"""Read the finished proof, checker and numerical receipts before recording the closure."""
from pathlib import Path
import csv,hashlib,json,re
from check_closed11 import ROOTS
def sha(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def read(p):return json.loads(Path(p+'.json').read_text())
def main():
    standard={'propext','Classical.choice','Quot.sound'}
    groups=[('search','SearchCharacterization',['FM06.Search.reaches_iff_closed']),('closed','Closed11',ROOTS),
            ('app','Consumers11',['FM06.C11.bach','FM06.C11.miller'])]
    pilot=['FM06.C10Pilot.Q'+str(e['q'])+'.fallback' for e in read('chunk10-frontier')['exceptions']]
    assert len(pilot)==22
    groups.append(('pilot','NextLifts',pilot))
    exports={}
    for prefix,mod,roots in groups:
        exp=read(prefix+'-export');p=Path(prefix+'-export.log')
        assert exp['exit']==0 and exp['command']==['leanexport',mod,'--',*roots]
        a,b=read(prefix+'-conron'),read(prefix+'-leanchecker')
        assert b['exit']==0 and 'Lean default kernel accepts the solution' in Path(prefix+'-leanchecker.log').read_text()
        log=Path(prefix+'-conron.log').read_text()
        ok=re.search(r'accepted (\d+) declarations \(--verified\)',log)
        decline=re.search(r'declined: non-standard axiom \[at axiom LLS\.chunk2_ok_0\._native\.native_decide\.ax_1_1, fold position \d+\]',log)
        assert (a['exit']==2 and decline and not ok) if prefix=='app' else (a['exit']==0 and ok and not decline)
        item=dict(roots=roots,sha256=sha(p),bytes=p.stat().st_size,
            conron_records=int(ok[1]) if ok else None,conron_exit=a['exit'],leanchecker_exit=b['exit'],
            conron_wall_seconds=a['wall_seconds'],leanchecker_wall_seconds=b['wall_seconds'],
            conron_cpu_seconds=a['cpu_seconds_including_path_lookup'],leanchecker_cpu_seconds=b['cpu_seconds_including_path_lookup'])
        if decline:item['conron_diagnostic']=decline[0]
        exports[prefix]=item
    log='\n'.join(Path(x+'.log').read_text() for x in ['SearchCharacterization','Closed11','Fallback11','Controls11','NextLifts'])
    for name in groups[0][-1]+ROOTS+pilot:
        expected=(f"'{name}' does not depend on any axioms" if name=='FM06.C11.row_count' else
                  f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]")
        assert expected in log,name
    for row in read('axiom-delta').values():
        assert row['added']==[] and row['removed_since_parent']==['LLS.chunk2_ok_11._native.native_decide.ax_1_1']
        assert set(row['retained'])==standard|{f'LLS.chunk2_ok_{i}._native.native_decide.ax_1_1' for i in range(11)}
    rows=read('rows');fams=read('families');ex=read('exhaustive')
    assert len(rows)==711 and rows[0]['a']==2**25 and rows[-1]['b']==2**26 and all(r['b']==s['a'] for r,s in zip(rows,rows[1:]))
    assert ex['moduli']==2**25 and len(ex['exhaustive_exceptions'])==2
    assert all(f['sha256']==sha(Path(p+'-export.log')) for p,f in exports.items())
    with Path('proof-sizes.csv').open('w',newline='') as f:
        wr=csv.writer(f,lineterminator='\n');wr.writerow(['module','source_bytes','source_sha256','olean_bytes','olean_sha256'])
        for p in sorted(Path('.').glob('*.olean')):
            s=p.with_suffix('.lean');wr.writerow([p.stem,s.stat().st_size,sha(s),p.stat().st_size,sha(p)])
    with Path('run-inventory.csv').open('w',newline='') as f:
        out=csv.writer(f,lineterminator='\n');out.writerow(['run','exit','wall_seconds','cpu_seconds_including_path_lookup','max_rss_bytes','command','receipt_sha256','log_sha256'])
        for p in sorted(Path('.').rglob('*.json')):
            obj=json.loads(p.read_text())
            if isinstance(obj,dict) and {'command','exit','wall_seconds'}<=obj.keys():
                out.writerow([str(p.with_suffix('')),obj['exit'],obj['wall_seconds'],obj['cpu_seconds_including_path_lookup'],obj['max_rss_bytes'],json.dumps(obj['command']),sha(p),sha(p.with_suffix('.log'))])
    res=dict(parent_commit='73044bed39433023eab3ff05569c7ed6eb5b5b79',LLS_commit=read('preflight')['LLS_commit'],
        standard_axioms=sorted(standard),range=[2**25,2**26],original_blocks=len(rows),cutoffs=len(fams),
        rows_passing_original_eight_bound=sum(r['cap']<r['bn'] for r in rows),
        rows_failing_original_eight_bound=sum(r['cap']>=r['bn'] for r in rows),
        tight_family_candidates=sum(f['candidates'] for f in fams),fallback_moduli=[e[1] for e in ex['exhaustive_exceptions']],
        original_native_axioms=15,previous_local_native_axioms=12,local_conditional_native_axioms=11,exports=exports)
    Path('results.json').write_text(json.dumps(res,indent=2)+'\n')
if __name__=='__main__':main()
