from concurrent.futures import ThreadPoolExecutor
from run_primary import run

def main():
    def build(i):
        name=f'Cert13_{i}'
        run(name,'1800','lean','-o',name+'.olean',name+'.lean')
    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(build,range(7)))
if __name__=='__main__':main()
