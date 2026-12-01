"""Regenerate the cap-705 prime table and Cesàro anchor using the archived exact-sum generator."""
from pathlib import Path
from tempfile import TemporaryDirectory
from contextlib import chdir
import argparse
import sys

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('prior',type=Path)
    args=parser.parse_args()
    sys.path.insert(0,str(args.prior.resolve()))
    from generate_chunk import prime_data,cesaro
    out=Path.cwd()
    with TemporaryDirectory() as tmp, chdir(tmp):
        prime_data(705)
        cesaro(705,705)
        table=Path('FastPrimeTable.lean').read_text().replace('W03Uniform.Tables','FM06.C13.Table705')
        anchor=Path('Ces705.lean').read_text().replace('import FastPrimeTable','import Table705').replace('W03Uniform.Tables','FM06.C13.Table705')
    (out/'Table705.lean').write_text(table)
    (out/'Ces705.lean').write_text(anchor)
if __name__=='__main__':main()
