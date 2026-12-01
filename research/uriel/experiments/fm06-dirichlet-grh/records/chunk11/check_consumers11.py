"""Check the local conditional consumers and verify the exact change in their trust assumptions."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import json
import re
import subprocess
from run_primary import run


def main():
    run('Consumers11','600','lean','-o','Consumers11.olean','Consumers11.lean')
    raw=Path('Consumers11.log').read_text()
    parsed={name:[v.strip() for v in values.split(',')] for name,values in
            re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]+)\]",raw)}
    base={'propext','Classical.choice','Quot.sound'}
    native=lambda i:f'LLS.chunk2_ok_{i}._native.native_decide.ax_1_1'
    delta={}
    for original,new in [('LLS.bach2_of_GRH','FM06.C11.bach'),('LLS.miller2_of_GRH','FM06.C11.miller')]:
        old,nxt=set(parsed[original]),set(parsed[new])
        assert old==base|{native(i) for i in range(15)},old
        assert nxt==old-{native(11),native(12),native(13),native(14)},nxt
        prev=set(parsed[new.replace('FM06.C11.','FM06.C13.')])
        assert prev==nxt|{native(11)}
        delta[new]={'removed_since_parent':sorted(prev-nxt),'removed':sorted(old-nxt),'added':sorted(nxt-old),'retained':sorted(nxt)}
    Path('axiom-delta.json').write_text(json.dumps(delta,indent=2)+'\n')
    names=['FM06.C11.bach','FM06.C11.miller']
    run('app-export','600','leanexport','Consumers11','--',*names)
    with ThreadPoolExecutor(max_workers=2) as pool:
        c=pool.submit(run,'app-conron','7200','con-ron','--verified','--jobs=1','app-export.log')
        l=pool.submit(run,'app-leanchecker','10800','leanchecker','--from-export','app-export.log')
        try:
            c.result()
        except subprocess.CalledProcessError as err:
            if err.returncode!=2:raise
        else:raise RuntimeError('Expected the explicit retained native-axiom refusal')
        l.result()
    txt=Path('app-conron.log').read_text()
    m=re.search(r'declined: non-standard axiom \[at axiom (LLS\.chunk2_ok_(\d+)\._native\.native_decide\.ax_1_1), fold position (\d+)\]',txt)
    assert m and int(m[2]) in set(range(11)),txt[-400:]
    assert 'Lean default kernel accepts the solution' in Path('app-leanchecker.log').read_text()
    print(m[0])


if __name__=='__main__':main()
