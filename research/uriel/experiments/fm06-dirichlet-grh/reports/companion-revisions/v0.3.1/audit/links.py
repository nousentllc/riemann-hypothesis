from pathlib import Path
import re,requests,json,sys,pymupdf
from concurrent.futures import ThreadPoolExecutor
from urllib.parse import urlsplit,unquote
folder=Path(sys.argv[1]);out=Path(sys.argv[2])
urls={}
for f in folder.rglob('*.pdf'):
 if len(sys.argv)>3 and not any(key in str(f) for key in sys.argv[3:]): continue
 doc=pymupdf.open(f)
 for i,page in enumerate(doc):
  for l in page.get_links():
   u=l.get('uri')
   if u and u.startswith('http'):urls.setdefault(u,[]).append(f'{f.name} p.{i+1}')
def go(kv):
 u,loc=kv;a=urlsplit(u);path=unquote(a.path);dest=u
 if a.netloc=='github.com':
  b=path.split('/')
  if len(b)>4 and b[3]=='blob':dest='https://raw.githubusercontent.com/'+ '/'.join([*b[1:3],*b[4:]])
  elif len(b)>5 and b[3:5]==['actions','runs']:dest='https://api.github.com/repos/'+ '/'.join(b[1:3])+('/actions/jobs/'+b[7] if len(b)>7 and b[6]=='job' else '/actions/runs/'+b[5])
 elif a.netloc=='doi.org':
  dest='https://zenodo.org/api/records/'+path.split('.')[-1] if 'zenodo' in path else 'https://api.crossref.org/works'+path
 try:
  with requests.get(dest,timeout=18,stream=True) as r:
   return dict(url=u,check_url=dest,http=r.status_code,occurrences=sorted(set(loc)))
 except requests.RequestException as e:return dict(url=u,check_url=dest,error=type(e).__name__,occurrences=sorted(set(loc)))
with ThreadPoolExecutor(7) as ex:resolved=list(ex.map(go,sorted(urls.items())))
out.write_text(json.dumps(resolved,indent=2)+'\n')
from collections import Counter
print('Unique targets',len(resolved),Counter(r.get('http') for r in resolved))
for row in resolved:
 if row.get('http')!=200:print(row)
