def main():
    import hashlib, json, pathlib, subprocess, time, urllib.request, urllib.error
    root = pathlib.Path(__file__).resolve().parents[5]
    dest = root / 'private_sources'
    dest.mkdir(exist_ok=True)
    targets = [
        ('Ankeny','senamakel/conjectures-lean','129ad575cc65def1860a32a691e106dfe1601bd7'),
        ('Miller','senamakel/conjectures-lean','b484d444b20cd5693d6a7117389eb6adc6ccfec4'),
        ('Erdos985','senamakel/erdos-985','9538edb73dc72c8fdc04b4e0df076c8930ee2fba'),
        ('Robin','senamakel/robin-rh','dfa8d63d0b935d1d17e8960c2291ba562bf60905'),
        ('mathlib','leanprover-community/mathlib4','fc4f59e577feb1a4956671bc04ac18aaaf8cd842')]
    receipts=[]
    for name,repo,rev in targets:
        row={'name':name,'repository':repo,'commit':rev,'url':f'https://codeload.github.com/{repo}/tar.gz/{rev}'}
        t=time.monotonic()
        try:
            path=dest / (name+'.tar.gz')
            subprocess.run(['curl','--fail','--location','--silent','--show-error','--max-time','120',row['url'],'-o',str(path)],check=True)
            row.update(bytes=path.stat().st_size,sha256=hashlib.sha256(path.read_bytes()).hexdigest())
            folder=dest/name
            folder.mkdir(exist_ok=True)
            subprocess.run(['tar','-xzf',str(path),'--strip-components=1','-C',str(folder)],check=True)
            row['status']='acquired'
        except Exception as e:
            row.update(status='blocked',error=str(e))
        row['wall_seconds']=time.monotonic()-t
        receipts.append(row)
        print(json.dumps(row),flush=True)
        with (dest/'acquisition-attempts.jsonl').open('a') as log:
            log.write(json.dumps(row)+'\n')
        (dest/'acquisition.json').write_text(json.dumps(receipts,indent=2)+'\n')

if __name__ == '__main__':
    main()
