"""Bind the cross-export structural comparison to the input and decode any differing reference names."""
import argparse,hashlib,json
from pathlib import Path
from link_export import table_name,format_name
def main(a):
    data=json.loads((a.work/'shared-declarations.json').read_text())
    ident=json.loads((a.work/'input-identity.json').read_text())
    if not (ident['bytes']==data['input_bytes']==62113469673 and ident['sha256']=='622184b4e2dd53b619a7d1ad1e0e6f50b833fafac08a4586c22254d2599d5717'):raise ValueError('Base identity')
    names=[None]
    source_sha=hashlib.sha256()
    target_ids=set(data['first_mismatching_reference_name_ids'])
    sample_types={}
    size=0
    with a.reference.open('rb') as h:
        for row in h:
            source_sha.update(row)
            size+=len(row)
            if row.startswith(b'{"in":'):
                v=json.loads(row)
                if v['in']!=len(names):raise ValueError('Name order')
                names.append(table_name(v))
            elif row.startswith((b'{"thm":',b'{"def":',b'{"opaque":',b'{"axiom":')):
                r=json.loads(row)
                kind,record=next(iter(r.items()))
                if record['name'] in target_ids:sample_types[record['name']]=kind
    data['first_differing_reference_names']=[format_name(names,i) for i in data['first_mismatching_reference_name_ids']]
    data['reference_sha256']=source_sha.hexdigest()
    if size!=data['reference_bytes'] or data['reference_sha256']!='cde003c86ed230781afe65e087043c6f7b1c1e24b0b9b604f42a8713bc588b43':raise ValueError('Reference identity')
    data['base_sha256']=ident['sha256']
    data['readers']='Pinned official exporter record ordering; whole structural keys compared with exact equality, simdjson 3.10.1.'
    data['scope']='Counts include individually named members of inductive groups. A group must match in its entirety. This is a serialization audit.'
    data['named_simple_record_kinds']={format_name(names,i):t for i,t in sample_types.items()}
    data["expression_comparison"]=a.mode
    a.output.write_text(json.dumps(data,indent=2)+'\n')
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for k in ('work','reference','output'):p.add_argument('--'+k,type=Path,required=True)
    p.add_argument("--mode",choices=("exact","ignore local binder names"),default="exact")
    main(p.parse_args())
