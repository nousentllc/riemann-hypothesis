def main():
    import pathlib, json, subprocess, time
    root=pathlib.Path(__file__).resolve().parents[5]
    lls=next((root/'private_sources').glob('lls-grh-*'))
    packages=json.loads((lls/'lake-manifest.json').read_text())['packages']
    logs=root/'research/uriel/experiments/fm06-dirichlet-grh/logs'
    results=[]
    for p in packages:
        d=lls/'.lake/packages'/p['name']
        url=p['url']
        fetchurl='https://github.com/senamakel/conjectures-lean.git' if p['name'] in ('Ankeny','Miller') else url
        if (d/'.git').exists():
            actual=subprocess.check_output(['git','-C',str(d),'rev-parse','HEAD'],text=True).strip()
            if actual!=p['rev']:
                raise RuntimeError('Existing package has another revision: '+p['name'])
            if subprocess.check_output(['git','-C',str(d),'diff','--name-only','HEAD'],text=True).strip():
                raise RuntimeError('Existing package has tracked changes: '+p['name'])
            print(json.dumps({'package':p['name'],'status':'already pinned','actual_commit':actual}),flush=True)
            continue
        t=time.monotonic()
        cmds=[['git','init','-q',str(d)],['git','-C',str(d),'remote','add','origin',url],
              ['git','-C',str(d),'fetch','--depth','1',fetchurl,p['rev']],
              ['git','-C',str(d),'checkout','--detach','FETCH_HEAD']]
        row={'package':p['name'],'commit':p['rev'],'original_url':url,'retrieval_url':fetchurl,'commands':cmds}
        try:
            with (logs/('fetch-'+p['name']+'.log')).open('w') as f:
                for cmd in cmds: subprocess.run(cmd,stdout=f,stderr=subprocess.STDOUT,check=True,timeout=180)
            row['actual_commit']=subprocess.check_output(['git','-C',str(d),'rev-parse','HEAD'],text=True).strip()
            row['status']='pinned' if row['actual_commit']==p['rev'] else 'MISMATCH'
        except Exception as e: row.update(status='blocked',error=str(e))
        row['wall_seconds']=time.monotonic()-t
        results.append(row)
        print(json.dumps(row),flush=True)
        (logs/'build-package-setup.json').write_text(json.dumps(results,indent=2))

if __name__=='__main__':
    main()
