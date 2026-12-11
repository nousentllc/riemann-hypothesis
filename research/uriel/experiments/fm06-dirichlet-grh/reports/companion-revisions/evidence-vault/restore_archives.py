#!/usr/bin/env python3
"""Reconstruct original, byte-identical FM-06 ZIPs from checked Git custody parts.
Python standard library only; no network, no new compression, no extraction of ZIP entries.
"""
import argparse, hashlib, json, pathlib, tempfile, zipfile, os, re, io
ROOT=pathlib.Path(__file__).resolve().parent

def require(condition,message):
    if not condition: raise ValueError(message)
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def safe(root,name):
    p=pathlib.PurePosixPath(name)
    require(not p.is_absolute() and '..' not in p.parts and '\\' not in name,'Unsafe relative name: '+name)
    result=(root/name).resolve();require(result.is_relative_to(root.resolve()),'Escaping path: '+name);return result

def read_parts(root,spec):
    chunks=[]
    for p in spec['parts']:
        b=safe(root,p['name']).read_bytes()
        require(len(b)==p['bytes'] and sha(b)==p['sha256'] and blob(b)==p['git_blob_sha'],'Part integrity failed: '+p['name'])
        chunks.append(b)
    b=b''.join(chunks);require(len(b)==spec['bytes'] and sha(b)==spec['sha256'],'Whole pack/base integrity failed');return b

def check_zip(b,spec):
    require(len(b)==spec['bytes'] and sha(b)==spec['sha256'],'Archive byte identity failed: '+spec['name'])
    require(blob(b)==spec['git_blob_sha'],'Archive Git identity failed: '+spec['name'])
    with zipfile.ZipFile(io.BytesIO(b)) as z:
        require(len(z.infolist())==spec['zip_members'] and z.testzip() is None,'ZIP inventory/CRC failed: '+spec['name'])

def publish_exact(root,name,b):
    p=safe(root,name)
    if p.exists():
        require(p.is_file() and p.read_bytes()==b,'Refusing to overwrite different file: '+str(p));return
    fd,tmp=tempfile.mkstemp(prefix='.fm06-',dir=root)
    try:
        with os.fdopen(fd,'wb') as f:f.write(b)
        os.link(tmp,p)
    finally:pathlib.Path(tmp).unlink(missing_ok=True)

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--base-dir',type=pathlib.Path,default=ROOT.parent/'archives',help='Existing v0.3.0 archive parts directory')
    ap.add_argument('--base-zip',type=pathlib.Path,help='Optional already restored exact v0.3.0 ZIP')
    ap.add_argument('--output-dir',type=pathlib.Path,help='Optional directory to write reconstructed ZIPs (no overwrite); omit to verify only')
    a=ap.parse_args();m=json.loads((ROOT/'manifest.json').read_text());require(m['schema']=='FM06-exact-zip-custody-v1','Unexpected schema')
    base=a.base_zip.read_bytes() if a.base_zip else read_parts(a.base_dir,m['base'])
    require(len(base)==m['base']['bytes'] and sha(base)==m['base']['sha256'],'Base ZIP identity mismatch')
    pack=read_parts(ROOT,m['pack'])
    if a.output_dir:a.output_dir.mkdir(parents=True,exist_ok=True)
    with zipfile.ZipFile(io.BytesIO(base)) as bz:
        require(bz.testzip() is None,'Base ZIP CRC failed')
        if a.output_dir:publish_exact(a.output_dir,m['base']['archive'],base)
        for spec in m['archives']:
            pieces=[]
            for kind,key,n in spec['segments']:
                require(type(n) is int and n>=0,'Invalid segment length')
                if kind=='member':b=bz.read(key)
                elif kind in ('base','pack'):
                    source=base if kind=='base' else pack
                    require(type(key) is int and key>=0 and key+n<=len(source),'Invalid segment range')
                    b=source[key:key+n]
                else:raise ValueError('Unknown segment type: '+kind)
                require(len(b)==n,'Segment size mismatch');pieces.append(b)
            b=b''.join(pieces);check_zip(b,spec)
            if a.output_dir:publish_exact(a.output_dir,spec['name'],b)
            print('PASS',spec['name'],len(b),sha(b))
    print('PASS: all',len(m['archives'])+1,'exact archive identities (including base)')

if __name__=='__main__':main()
