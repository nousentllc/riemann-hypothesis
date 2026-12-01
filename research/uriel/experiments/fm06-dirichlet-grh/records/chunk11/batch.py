"""Compile a named, dependency-independent group and stop on a failed Lean exit."""
import sys,subprocess
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
def main():
    def build(p):
        subprocess.run([sys.executable,'check.py',p.stem,'1500','lean','-o',p.stem+'.olean',p.name],check=True,stdout=subprocess.DEVNULL)
    with ThreadPoolExecutor(max_workers=int(sys.argv[2])) as ex:
        list(ex.map(build,sorted(Path('.').glob(sys.argv[1]))))
if __name__=='__main__':main()
