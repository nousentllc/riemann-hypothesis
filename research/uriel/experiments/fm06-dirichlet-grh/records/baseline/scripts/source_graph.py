def main():
    import pathlib,re,json,hashlib
    root=pathlib.Path(__file__).resolve().parents[5]
    out=pathlib.Path(__file__).resolve().parents[1]
    lls=next((root/'private_sources').glob('lls-grh-*'))
    dirs=[lls]+[lls/'.lake/packages'/n for n in ['Ankeny','Miller','Erdos985','Robin']]
    modules={}
    for d in dirs:
        for f in d.rglob('*.lean'):
            rel=f.relative_to(d)
            if '.lake' in rel.parts or '.git' in rel.parts: continue
            modules['.'.join(rel.with_suffix('').parts)]=(d,f)
    todo=['LLS.Bach2.Main2'];seen=set();edges=[];missing=set();scans=[]
    while todo:
        name=todo.pop()
        if name in seen:continue
        seen.add(name)
        if name not in modules:missing.add(name);continue
        d,f=modules[name];text=f.read_text()
        imports=re.findall(r'^import\s+([^\n]+)',text,re.M)
        for line in imports:
            for dep in line.split('--')[0].split():edges.append([name,dep]);todo.append(dep)
        for i,line in enumerate(text.splitlines(),1):
            if re.search(r'\b(sorry|axiom|native_decide|unsafe|implemented_by|extern)\b',line):
                scans.append({'module':name,'line':i,'text':line,'scope':'lexical candidate, comments included'})
    payload={'entry':'LLS.Bach2.Main2','resolved_project_modules':len(seen-missing),'external_modules':sorted(missing),'edges':edges,'lexical_candidates':scans,'caution':'Import reachability is not elaborated theorem dependency or axiom closure.'}
    (out/'evidence/import-scan.json').write_text(json.dumps(payload,indent=2))
    targets=[('Ankeny/Statement.lean',root/'private_sources/Ankeny/Ankeny/Statement.lean'),('Miller/Statement.lean',root/'private_sources/Miller/Miller/Statement.lean'),('Erdos985/Statement.lean',root/'private_sources/Erdos985/Erdos985/Statement.lean'),('LLS/Bach2/Main2.lean',lls/'LLS/Bach2/Main2.lean'),('Unconditional/LLSUnconditional.lean',lls/'Unconditional/LLSUnconditional.lean')]
    decl=[]
    for label,f in targets:
        lines=f.read_text().splitlines()
        for i,line in enumerate(lines):
            if re.match(r'(?:noncomputable )?(?:def|theorem) ',line):
                j=i+1
                while j<len(lines) and lines[j].strip():j+=1
                decl.append({'source':label,'line':i+1,'text':'\n'.join(lines[i:j]),'sha256':hashlib.sha256(f.read_bytes()).hexdigest(),'status':'literal source only; see build receipts separately'})
    (out/'evidence/statement-manifest.json').write_text(json.dumps(decl,indent=2))
    print(json.dumps({'resolved_modules':payload['resolved_project_modules'],'external_modules':len(missing),'lexical_candidates':len(scans),'declarations':len(decl)}))

if __name__=='__main__':main()
