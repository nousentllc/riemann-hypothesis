"""Add a fresh axiom record to a small template and require the linker to refuse it."""
import argparse,json
from pathlib import Path
from link_export import make_suffix

def main(work):
    source=work/'client.ndjson'
    rows=[json.loads(l) for l in source.read_bytes().splitlines()]
    row=next(r['axiom'] for r in rows if 'axiom' in r)
    i=1+max(r['in'] for r in rows if 'in' in r)
    rows.extend([{'in':i,'str':{'pre':0,'str':'UnpermittedDependency'}},{'axiom':{**row,'name':i}}])
    tmp=work/'extra-axiom.ndjson'
    tmp.write_bytes(b''.join(json.dumps(r,sort_keys=True,separators=(',',':')).encode()+b'\n' for r in rows))
    result={'rejected':False}
    dest=work/'invalid-suffix.ndjson'
    try:
        make_suffix(argparse.Namespace(template=tmp,counts=work/'counts.json',index=work/'index.ndjson.zst',output=dest,
                    audit=work/'invalid-audit.json',provider='FM06.LinkTest.seed',target='FM06.LinkTest.result'))
    except ValueError as err:
        result={'rejected':str(err)=='Partial inductive group or new axiom','message':str(err),'output_created':dest.exists()}
    if not result['rejected'] or result['output_created']:raise ValueError('The negative control failed')
    (work/'axiom-guard.json').write_text(json.dumps(result,indent=2)+'\n')
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('work',type=Path);main(p.parse_args().work)
