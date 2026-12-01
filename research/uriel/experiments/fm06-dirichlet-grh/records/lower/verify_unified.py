"""Check exactly the original schedules and their downstream assumption changes."""
from pathlib import Path
import argparse
import json

from verify import STANDARD, read_axioms, export, run


def field_roots(module, chunks, whole, export_whole):
    actual=read_axioms(module+'.log')
    roots=[]
    for i in chunks:
        stem=f'FM06.Lower.C{i}'
        regular=[f'{stem}.{name}' for name in ('closed','sound','all_blocks')]
        count=f'{stem}.row_count'
        assert all(actual[n]==STANDARD for n in regular)
        assert actual[count]==set()
        roots.extend([*regular,count])
    assert actual[whole]==STANDARD
    if export_whole:
        roots.append(whole)
    return roots


def downstream(template, source, chunks):
    text=f'import {source}\n'+template.read_text()
    text=text.replace('namespace FM06.C11','namespace FM06.LowerFinal').replace('end FM06.C11','end FM06.LowerFinal')
    text=text.replace('checkChunk_sound chunk11 q','checkChunk_sound FM06.C11.chunk11 q')
    text=text.replace('#print axioms FM06.C13.','#print axioms FM06.C11.')
    text=text.replace('import Consumers13','import Consumers11')
    for i in chunks:
        old=f'LLS.chunk2_ok_{i} q'
        assert old in text
        text=text.replace(old,f'FM06.Lower.C{i}.closed q')
    Path('LowerConsumers.lean').write_text(text)
    run('LowerConsumers',1800,'lean','-o','LowerConsumers.olean','LowerConsumers.lean')
    ax=read_axioms('LowerConsumers.log')
    old_native={f'LLS.chunk2_ok_{i}._native.native_decide.ax_1_1' for i in range(11)}
    new_native={f'LLS.chunk2_ok_{i}._native.native_decide.ax_1_1' for i in range(min(chunks))}
    delta={}
    roots=[]
    for name in ('bach','miller'):
        previous=f'FM06.C11.{name}'
        current=f'FM06.LowerFinal.{name}'
        assert ax[previous]==STANDARD|old_native
        assert ax[current]==STANDARD|new_native
        delta[current]=dict(removed=sorted(ax[previous]-ax[current]),added=[],retained=sorted(ax[current]))
        roots.append(current)
    Path('axiom-delta.json').write_text(json.dumps(delta,indent=2)+'\n')
    export('LowerConsumers',roots,'conditional-lower',True)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--consumers-template',type=Path)
    ap.add_argument('--extended',action='store_true')
    a=ap.parse_args()
    if a.extended:
        module='LowerExtended'
        chunks=(5,6,7)
        whole='FM06.LowerExtended.contiguous_good'
        label='extended-campaign'
    else:
        module='LowerUnified'
        chunks=(8,9,10)
        whole='FM06.LowerCampaign.contiguous_good'
        label='lower-campaign'
    if a.consumers_template:
        downstream(a.consumers_template,module,tuple(range(min(chunks),11)))
    else:
        export(module,field_roots(module,chunks,whole,not a.extended),label)


if __name__=='__main__':
    main()
