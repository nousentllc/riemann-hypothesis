"""Export the proved upstream fields and confirm the exact conditional axiom delta."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

from scan import RANGES

STANDARD={'propext','Classical.choice','Quot.sound'}
ROOT='FM06.Lower'


def run(name,seconds,*cmd):
    subprocess.run([sys.executable,'check.py',name,str(seconds),*cmd],check=True)


def read_axioms(log):
    text=Path(log).read_text()
    info={name:set(ax.strip() for ax in body.split(','))
          for name,body in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]+)\]",text)}
    info.update({n:set() for n in re.findall(r"'([^']+)' does not depend on any axioms",text)})
    return info


def field(idx):
    module=f'LowerClosed{idx}'
    prefix=f'{ROOT}.C{idx}'
    roots=[f'{prefix}.{m}' for m in ('closed','sound','all_blocks','row_count')]
    axioms=read_axioms(module+'.log')
    assert all(axioms[r]==STANDARD for r in roots[:3]) and axioms[roots[3]]==set()
    return module,roots


def export(module, roots, label, conditional=False):
    run(label+'-export',1200,'leanexport',module,'--',*roots)
    stream=label+'-export.log'
    with ThreadPoolExecutor(max_workers=2) as pool:
        conron=pool.submit(run,label+'-conron',14400,'con-ron','--verified',
                           '--jobs=1' if conditional else '--jobs=2','--progress=5000',stream)
        lean=pool.submit(run,label+'-leanchecker',14400,'leanchecker','--from-export',stream)
        try:
            conron.result()
        except subprocess.CalledProcessError as e:
            if not conditional or e.returncode!=2:
                raise
        else:
            if conditional:
                raise AssertionError('Expected the retained native-axiom refusal')
        lean.result()
    msg=Path(label+'-conron.log').read_text()
    accepted=re.search(r'accepted (\d+) declarations \(--verified\)',msg)
    refused=re.search(r'declined: non-standard axiom \[at axiom LLS\.chunk2_ok_0\._native\.native_decide\.ax_1_1, fold position \d+\]',msg)
    assert (refused and not accepted) if conditional else (accepted and not refused)
    assert 'Lean default kernel accepts the solution' in Path(label+'-leanchecker.log').read_text()
    path=Path(stream)
    with path.open('rb') as f:
        sha=hashlib.file_digest(f,'sha256').hexdigest()
    record=dict(roots=roots,standard_axioms=sorted(STANDARD),bytes=path.stat().st_size,
                sha256=sha,conron_declarations=int(accepted[1]) if accepted else None,
                conron_diagnostic=refused[0] if refused else None)
    for n in ('export','conron','leanchecker'):
        record[n]=json.loads(Path(f'{label}-{n}.json').read_text())
    Path(f'{label}-result.json').write_text(json.dumps(record,indent=2)+'\n')
    print(label,sha,record['conron_declarations'],flush=True)


def consumers(chunks, template):
    text=template.read_text()
    text=''.join(f'import LowerClosed{i}\n' for i in chunks)+text
    text=text.replace('namespace FM06.C11','namespace FM06.LowerFinal').replace('end FM06.C11','end FM06.LowerFinal')
    text=text.replace('checkChunk_sound chunk11 q','checkChunk_sound FM06.C11.chunk11 q')
    text=text.replace('#print axioms FM06.C13.','#print axioms FM06.C11.')
    text=text.replace('import Consumers13','import Consumers11')
    for i in chunks:
        needle=f'LLS.chunk2_ok_{i} q'
        assert needle in text
        text=text.replace(needle,f'{ROOT}.C{i}.closed q')
    module='LowerConsumers'
    Path(module+'.lean').write_text(text)
    run(module,1200,'lean','-o',module+'.olean',module+'.lean')
    ax=read_axioms(module+'.log')
    delta={}
    roots=[]
    for name in ('bach','miller'):
        old=f'FM06.C11.{name}'
        new=f'FM06.LowerFinal.{name}'
        roots.append(new)
        removed={f'LLS.chunk2_ok_{i}._native.native_decide.ax_1_1' for i in chunks}
        original=STANDARD|{f'LLS.chunk2_ok_{i}._native.native_decide.ax_1_1' for i in range(11)}
        assert ax[old]==original and ax[new]==original-removed
        delta[new]=dict(removed=sorted(removed),retained=sorted(ax[new]),added=[])
    Path('axiom-delta.json').write_text(json.dumps(delta,indent=2)+'\n')
    export(module,roots,'conditional-lower',True)


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('chunks',type=int,nargs='+')
    cli.add_argument('--consumers-template',type=Path)
    cli.add_argument('--combined',action='store_true')
    a=cli.parse_args()
    if a.consumers_template:
        consumers(a.chunks,a.consumers_template)
    elif a.combined:
        fields=[field(idx) for idx in a.chunks]
        numbers=sorted(a.chunks)
        module='LowerCampaign'
        sources=[f'import {m}' for m,_ in fields]
        names=[r for _,roots in fields for r in roots]
        contiguous=numbers==list(range(numbers[0],11))
        full='FM06.LowerCampaign.contiguous_good'
        if contiguous:
            sources+=['import Closed11','import Closed13','import FullChunk','import Cover',
                      'set_option exponentiation.threshold 4096','namespace FM06.LowerCampaign',
                      f'theorem contiguous_good (q : Nat) (hlo : {RANGES[numbers[0]][0]} ≤ q)',
                      '    (hhi : q < 2^2500) : LLS.Good2 q := by']
            ordered=[(RANGES[i][1],f'FM06.Lower.C{i}.sound') for i in numbers]
            ordered+=[('2^26','FM06.C11.chunk11_sound'),
                      ('2^27','LLS.Check.checkChunk_sound W03Uniform.Chunk12.chunk12_ok'),
                      ('2^100','LLS.Check.checkChunk_sound FM06.C13.chunk13')]
            for cut,proof in ordered:
                sources+=[f'  rcases lt_or_ge q ({cut}) with h | h',
                          f'  · exact {proof} q (by omega) h']
            sources+=['  exact FM06.Dyadic.whole q h hhi','#check contiguous_good',
                      '#print axioms contiguous_good','end FM06.LowerCampaign']
            names.append(full)
        Path(module+'.lean').write_text('\n'.join(sources)+'\n')
        run(module,1200,'lean','-o',module+'.olean',module+'.lean')
        if contiguous:
            assert read_axioms(module+'.log')[full]==STANDARD
        export(module,names,'lower-campaign')
    else:
        for idx in a.chunks:
            module,roots=field(idx)
            export(module,roots,f'chunk{idx}')


if __name__=='__main__':
    main()
