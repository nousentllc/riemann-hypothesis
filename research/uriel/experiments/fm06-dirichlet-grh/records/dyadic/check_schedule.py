"""Build row groups and check the exact upstream field with both export programs."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from finish_schedule import main as finish
from run_primary import run

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--first',type=int,default=0,choices=range(0,2400,200))
    args=p.parse_args()
    def build_group(start):
        name=f'Rows{start}'
        run(name,'1800','lean','-o',name+'.olean',name+'.lean')
    for start in range(args.first,800,200):
        build_group(start)
    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(build_group,range(max(800,args.first),2400,200)))
    finish()
if __name__=='__main__':
    main()
