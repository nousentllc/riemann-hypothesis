def main():
    import ast,csv,hashlib,json,math,pathlib,re,time
    root=pathlib.Path(__file__).resolve().parents[5]
    out=pathlib.Path(__file__).resolve().parents[1]
    lls=next((root/'private_sources').glob('lls-grh-*'))
    manifest=json.loads((lls/'lake-manifest.json').read_text())
    rows=[]
    for p in manifest['packages']:
        d=lls/'.lake/packages'/p['name']
        licenses=[{'path':str(f.relative_to(d)),'sha256':hashlib.sha256(f.read_bytes()).hexdigest()} for f in d.rglob('*') if f.is_file() and '.git' not in f.parts and '.lake' not in f.relative_to(d).parts and ('license' in f.name.lower() or 'copying' in f.name.lower())]
        rows.append({**p,'licenses':licenses,'top_level_license_found':any('/' not in f['path'] for f in licenses)})
    (out/'evidence/dependency-license-manifest.json').write_text(json.dumps(rows,indent=2))
    source_rows=[]
    for name,d,key in [('LLS',lls,'lls-tree'),('Ankeny',root/'private_sources/Ankeny','ankeny-tree'),('Miller',root/'private_sources/Miller','miller-tree')]:
        saved=json.loads((out/'evidence'/f'{key}.json').read_text())
        tree=json.loads(saved['value']['structuredContent']['content'])
        assert not tree.get('truncated')
        for item in tree['tree']:
            if item['type']!='blob': continue
            f=d/item['path']; data=f.read_bytes()
            blob=hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
            assert blob==item['sha'],str(f)
            source_rows.append({'package':name,'path':item['path'],'git_blob':blob,'sha256':hashlib.sha256(data).hexdigest(),'bytes':len(data)})
    (out/'evidence/verified-source-files.json').write_text(json.dumps(source_rows,indent=2))
    P=2**20
    chunks=[(1024,10,3,2**17),(1024,10,2**17,2**18),(1024,10,2**18,2**19),(1024,10,2**19,2**20),(1024,10,2**20,2**21),(1024,10,2**21,3*P),(1024,10,3*P,2**22),(1024,10,2**22,6*P),(1024,10,6*P,2**23),(1024,10,2**23,2**24),(1024,10,2**24,2**25),(1024,10,2**25,2**26),(1024,10,2**26,2**27),(1024,4,2**27,2**100),(64,0,2**100,2**2500)]
    cr=[]
    for i,(m,w,lo,hi) in enumerate(chunks):
        text=(lls/f'LLS/Compute2/C2_{i}.lean').read_text()
        match=re.search(r'checkChunk (\d+) (\d+) \(([^)]*)\) \(([^)]*)\)',text)
        assert match
        def integer(s):
            return math.prod([1]) * (int(s.split('^')[0])**int(s.split('^')[1]) if '^' in s else int(s))
        assert (int(match[1]),int(match[2]),integer(match[3]),integer(match[4]))==(m,w,lo,hi)
        assert i==0 or chunks[i-1][3]==lo
        a=lo;blocks=0
        while a<hi: a=min(hi,a+max(1,a>>w));blocks+=1
        cr.append({'chunk':i,'m':m,'w':w,'lo':str(lo),'hi_exclusive':str(hi),'blocks':blocks,'native_decide_occurrences':text.count('  native_decide')})
    (out/'evidence/finite-range-manifest.json').write_text(json.dumps({'coverage':'3 <= q < 2^2500','tail':'q >= 2^2500','chunks':cr,'total_blocks':sum(x['blocks'] for x in cr),'status':'source boundaries checked; Boolean truth not inferred'},indent=2))
    t=time.perf_counter();cpu=time.process_time();data=[]
    for q in range(3,2001):
        units={a for a in range(1,q) if math.gcd(a,q)==1}
        reached={1};gens=[];threshold=1
        for a in range(2,q):
            if a not in units or a in reached: continue
            gens.append(a);threshold=a;old=set(reached);x=a
            while x not in old:
                reached.update((x*h)%q for h in old);x=x*a%q
            if reached==units: break
        assert reached==units
        nonunit=next((a for a in range(2,q+1) if math.gcd(a,q)!=1),q)
        data.append({'q':q,'unit_threshold':threshold,'nonunit_allowed_threshold':min(threshold,nonunit),'generators':' '.join(map(str,gens)),'unit_ratio':threshold/math.log(q)**2,'nonunit_ratio':min(threshold,nonunit)/math.log(q)**2})
    with (out/'evidence/subgroup-controls.csv').open('w') as f:
        w=csv.DictWriter(f,fieldnames=list(data[0]));w.writeheader();w.writerows(data)
    result={'range':[3,2000],'moduli':len(data),'max_unit':max(data,key=lambda r:r['unit_ratio']),'max_nonunit':max(data,key=lambda r:r['nonunit_ratio']),'sharp_nonunit_lower_bound_at_q3':2/math.log(3)**2,'wall_seconds':time.perf_counter()-t,'core_seconds':time.process_time()-cpu,'scope':'finite group generation controls, not uniform bound or GRH proof'}
    (out/'logs/subgroup-controls.json').write_text(json.dumps(result,indent=2));print(json.dumps(result));print('Verified Git blobs:',len(source_rows));print('Finite blocks:',sum(x['blocks'] for x in cr))

if __name__=='__main__':
    main()
