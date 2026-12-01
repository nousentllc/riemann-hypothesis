"""Generate the exact rational Cesàro certificates at all distinct original cutoffs."""
import sys,json
from pathlib import Path
from tempfile import TemporaryDirectory
from contextlib import chdir
def main():
    prior=Path(sys.argv[1]).resolve();sys.path.insert(0,str(prior))
    from generate_chunk import cesaro
    root=Path.cwd()
    for v in json.loads(Path('families.json').read_text()):
        x=v['x']
        with TemporaryDirectory() as tmp, chdir(tmp):
            cesaro(x,700)
            s=Path(f'Ces{x}.lean').read_text().replace(f'W03Uniform.C{x}',f'FM06.C11.Sum{x}')
            (root/f'C11Sum{x}.lean').write_text(s)
if __name__=='__main__':main()
