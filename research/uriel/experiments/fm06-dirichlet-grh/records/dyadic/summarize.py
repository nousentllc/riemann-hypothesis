"""Assert theorem closure, checker dispositions, and hashes before assembling the research record."""
import csv
import hashlib
import json
from pathlib import Path
import re

def sha(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()

def receipt(stem):
    return json.loads(Path(stem+'.json').read_text())

def main():
    expected={'cover':0,'schedule':0,'app':2}
    info={}
    for prefix,con_exit in expected.items():
        exp=Path(prefix+'-export.log')
        con=receipt(prefix+'-conron')
        lean=receipt(prefix+'-leanchecker')
        assert receipt(prefix+'-export')['exit']==0 and lean['exit']==0 and con['exit']==con_exit
        assert 'Lean default kernel accepts the solution' in Path(prefix+'-leanchecker.log').read_text()
        log=Path(prefix+'-conron.log').read_text()
        accepted=re.search(r'accepted (\d+) declarations \(--verified\)',log)
        declined=re.search(r'declined: non-standard axiom \[at axiom LLS\.chunk2_ok_0\._native\.native_decide\.ax_1_1, fold position \d+\]',log)
        assert bool(accepted)==(con_exit==0) and bool(declined)==(con_exit==2)
        info[prefix]={'sha256':sha(exp),'bytes':exp.stat().st_size,'conron_records':int(accepted[1]) if accepted else None,
                      'conron_exit':con_exit,'leanchecker_exit':0,'conron_wall_seconds':con['wall_seconds'],
                      'leanchecker_wall_seconds':lean['wall_seconds']}
        if declined:
            info[prefix]['conron_diagnostic']=declined[0]
    closures=json.loads(Path('axiom-delta.json').read_text())
    standard={'propext','Classical.choice','Quot.sound'}
    retained={f'LLS.chunk2_ok_{i}._native.native_decide.ax_1_1' for i in range(15) if i not in (12,14)}
    assert len(closures)==2
    for row in closures.values():
        assert row['added']==[] and set(row['retained'])==retained|standard
    modules=['BoundedTable','UniformTools','Dyadic','Data','Boundary','PrimeTable','Cover','Schedule','Arithmetic',
             *[f'Rows{i}' for i in range(0,2400,200)],'OriginalSchedule','Consumers']
    with Path('proof-sizes.csv').open('w',newline='') as f:
        writer=csv.writer(f,lineterminator='\n')
        writer.writerow(['module','source_bytes','source_sha256','olean_bytes','olean_sha256'])
        for module in modules:
            source=Path(module+'.lean')
            compiled=Path(module+'.olean')
            writer.writerow([module,source.stat().st_size,sha(source),compiled.stat().st_size,sha(compiled)])
    timings=[]
    for p in sorted(Path('.').glob('*.json')):
        obj=json.loads(p.read_text())
        if isinstance(obj,dict) and {'command','exit','wall_seconds'}<=obj.keys():
            timings.append([p.stem,obj['exit'],obj['wall_seconds'],obj.get('cpu_seconds_including_path_lookup'),
                            obj.get('max_rss_bytes'),json.dumps(obj['command']),
                            sha(p),sha(p.with_suffix('.log')) if p.with_suffix('.log').is_file() else ''])
    with Path('run-inventory.csv').open('w',newline='') as f:
        out=csv.writer(f,lineterminator='\n')
        out.writerow(['label','exit','wall_seconds','cpu_seconds_including_lake_lookup','peak_rss_bytes','argv','receipt_sha256','log_sha256'])
        out.writerows(timings)
    summary={'LLS_commit':'649ccd812871bba1c41e7a9783ac267d4bdce574',
             'base_git_commit':'ed512f724635f5c665296d57e44babbdc6814166',
             'closed_on_standard_axioms':['exact chunk 14 Boolean','scheduled Good2 interval',
                 'adaptive Good2 interval through exponent 2776','13 exact endpoint characterizations'],
             'original_native_count':15,'prior_local_native_count':14,'local_conditional_native_count':13,
             'removed_chunk_ids':[12,14],'newly_removed_chunk_id':14,'api_calls':0,'paid_compute_usd':'0.00',
             'range_audit':receipt('audit'),'chunk13_preflight':receipt('scout13'),'exports':info,
             'schedule_group_wall_seconds_sum':sum(receipt(f'Rows{i}')['wall_seconds'] for i in range(0,2400,200)),
             'schedule_group_cpu_seconds_sum':sum(receipt(f'Rows{i}')['cpu_seconds_including_path_lookup'] for i in range(0,2400,200))}
    Path('results.json').write_text(json.dumps(summary,indent=2)+'\n')
    print(json.dumps(summary['exports']))
if __name__=='__main__':
    main()
