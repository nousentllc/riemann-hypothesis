"""Build the numeric modules using at most two concurrent local Lean processes."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import subprocess
import sys


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('group',choices=['Ces','BudgetFamily'])
    p.add_argument('--first',type=int,default=688)
    p.add_argument('--last',type=int,default=700)
    p.add_argument('--jobs',type=int,choices=(1,2),default=1)
    args=p.parse_args()
    def run(x):
        mod=f'{args.group}{x}'
        subprocess.run([sys.executable,'check.py','build-'+mod,'900','lean','-o',mod+'.olean',mod+'.lean'],check=True)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        list(pool.map(run,range(args.first,args.last+1)))


if __name__=='__main__':main()
