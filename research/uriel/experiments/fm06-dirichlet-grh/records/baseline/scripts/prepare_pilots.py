def main():
    import hashlib,json,pathlib,shutil
    artifact=pathlib.Path(__file__).resolve().parents[1]
    root=artifact.parents[3]
    lls=root/'private_sources/lls-grh-649ccd812871bba1c41e7a9783ac267d4bdce574'
    pilot=root/'private_sources/core-pilot'
    pilot.mkdir(parents=True,exist_ok=True)
    pairs=[(lls/'LLSCheck.lean',pilot/'LLSCheck.lean'),(lls/'.lake/packages/Ankeny/AnkenyCheck.lean',pilot/'AnkenyCheck.lean')]
    rows=[]
    for source,target in pairs:
        shutil.copyfile(source,target)
        rows.append({'source':str(source),'target':str(target),'sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'unchanged_copy':source.read_bytes()==target.read_bytes()})
    for p in (artifact/'lean/core').iterdir():
        if p.is_file(): shutil.copyfile(p,pilot/p.name)
    for source,name in [('AllNaturals.lean','FM06AllNaturals.lean'),('CertifiedCutoff.lean','FM06CertifiedCutoff.lean'),('GRHAdapter.lean','FM06GRHAdapter.lean'),('CertificateInterface.lean','FM06CertificateInterface.lean'),('GeneratorCertificates.lean','FM06GeneratorCertificates.lean'),('PrintFinals.lean','FM06PrintFinals.lean')]:
        shutil.copyfile(artifact/'lean'/source,lls/name)
    (artifact/'evidence/pilot-source-copies.json').write_text(json.dumps(rows,indent=2)+'\n')
    print(json.dumps(rows,indent=2))

if __name__=='__main__':
    main()
