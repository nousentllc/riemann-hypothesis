from pathlib import Path
from assemble import ROOTS
from run_primary import run,check_export

def main():
    run('Closed13','900','lean','-o','Closed13.olean','Closed13.lean')
    roots=['FM06.C13.'+n for n in ROOTS]
    out=Path('Closed13.log').read_text()
    for name in roots:
        assert f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" in out,name
    check_export('chunk 13 split, suffix, and original field','Closed13',roots,'closed-',workers=3)
if __name__=='__main__':main()
