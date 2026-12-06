"""Check the actual serialized Ankeny interface against the preserved provider and export a bound-abstracted control."""
import argparse
import hashlib
import json
import mmap
from pathlib import Path
from link_export import index_template,format_name,transform_expr

def run(a):
    with a.template.open("rb") as f,mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ) as mm:
        trie,names,offsets,decls=index_template(mm)
        def name(s):
            n=0
            for x in s.split("."):n=trie[n,"str",x]
            return n
        provider=name("FM06.ProviderReplay.bach")
        cond=name("FM06.LogGap.unlimitedMiller_iff_prime")
        target=name("FM06.Primality.decidesPrime")
        signature=next(r['axiom'] for r in decls if 'axiom' in r and r['axiom']['name']==provider)
        final=next(r['thm'] for r in decls if 'thm' in r and r['thm']['name']==target)
        def ex(i):
            mm.seek(offsets[i]);r=json.loads(mm.readline())
            if r['ie']!=i:raise ValueError(i)
            return r
        levels={0:'zero'}
        for raw in f:
            if raw.startswith(b'{"il":'):
                r=json.loads(raw);k,=(k for k in r if k!='il');v=r[k]
                levels[r['il']]={k:format_name(names,v) if k=='param' else ([levels[x] for x in v] if isinstance(v,list) else levels[v])}
        def tree(i):return transform_expr(ex(i),lambda n:format_name(names,n),tree,levels.__getitem__)
        typ=tree(signature['type'])
        original=json.loads(a.original.read_text())
        if typ!=original['resolved_type']:raise ValueError('Bach interface differs from archived proof type')
        n=ex(final['type'])['forallE'];idx=len(offsets)
        next_name=len(names)
        entries=[{'in':next_name,'str':{'pre':name('FM06.Primality'),'str':'referenceOfExactBachType'}}]
        def emit(k,v):
            nonlocal idx
            i=idx;idx+=1;entries.append({'ie':i,k:v});return i
        def app(f,x):return emit('app',{'fn':f,'arg':x})
        h=dict(name=0,type=signature['type'],binderInfo='default')
        fulltype=emit('forallE',{**h,'body':final['type']})
        # Under two binders, the proof argument is bvar 1 and the input is bvar 0.
        cf=emit('const',{'name':cond,'us':[]})
        body=app(app(cf,emit('bvar',1)),emit('bvar',0))
        val=emit('lam',{**h,'body':emit('lam',{**n,'body':body})})
        entries.append({'thm':{'name':next_name,'levelParams':[],'all':[next_name],'type':fulltype,'value':val}})
        mm.seek(0)
        with a.output.open('wb') as out:
            for raw in iter(mm.readline,b''):
                if raw.startswith(b'{"axiom":') and json.loads(raw)['axiom']['name']==provider:continue
                if raw.startswith(b'{"thm":') and json.loads(raw)['thm']['name']==target:continue
                out.write(raw)
            for r in entries:out.write(json.dumps(r,sort_keys=True,separators=(',',':')).encode()+b'\n')
        with a.output.open('rb') as inp:digest=hashlib.file_digest(inp,'sha256').hexdigest()
        a.receipt.write_text(json.dumps(dict(proven_bach_type_matches_source_fixture=True,
            full_archived_proof_id=original['source_proof_id'],full_archived_type_id=original['source_type_id'],
            resolved_bach_type=typ,control='FM06.Primality.referenceOfExactBachType',control_sha256=digest,
            control_bytes=a.output.stat().st_size),indent=2)+'\n')
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for k in ('template','original','output','receipt'):p.add_argument('--'+k,type=Path,required=True)
    run(p.parse_args())
