"""Build the independent sweep, compare every row with the supplied ZIP, and hash it."""
from pathlib import Path
from zipfile import ZipFile
import hashlib
import json
import subprocess
import sys
import tempfile

def main(archive):
    folder=Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory() as td, ZipFile(archive) as z:
        tmp=Path(td)
        subprocess.run(['c++','-std=c++17','-O2',str(folder/'sweep10m.cpp'),'-o',str(tmp/'sweep')],check=True)
        with (tmp/'records.csv').open('wb') as f:
            subprocess.run([str(tmp/'sweep'),'10000000',str(tmp/'all.csv')],check=True,stdout=f)
        with (tmp/'all.csv').open('rb') as rows:
            assert rows.readline()==b'n,G\n'
            out=bytearray(10000001)
            count=0
            for i,row in enumerate(rows,3):
                n,g=map(int,row.split(b','))
                assert n==i
                out[n]=g
                count+=1
        assert count==9999998
        assert out==z.read('bach-notes/data/G_upto_10000000.u8')
        assert (tmp/'records.csv').read_bytes()==(folder/'records10m.csv').read_bytes()
    print(json.dumps(dict(moduli_compared=count,bytes_compared=len(out),
                          table_sha256=hashlib.sha256(out).hexdigest()),indent=2))
if __name__=='__main__':
    main(Path(sys.argv[1]))
