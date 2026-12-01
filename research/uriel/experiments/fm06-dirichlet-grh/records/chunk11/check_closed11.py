"""Export the original schedule, its quantified conclusion, and both fallback witnesses."""
from run_primary import run,check_export
from pathlib import Path
ROOTS=['FM06.C11.all_blocks','FM06.C11.row_count','FM06.C11.chunk11','FM06.C11.chunk11_sound',
       'FM06.C11.control35225190','FM06.C11.control38798760','FM06.C11.Q35225190.fallback','FM06.C11.Q38798760.fallback']
def main():
    log=Path('Closed11.log').read_text()+Path('Fallback11.log').read_text()+Path('Controls11.log').read_text()
    for root in ROOTS:
        expected=(f"'{root}' does not depend on any axioms" if root=='FM06.C11.row_count' else
                  f"'{root}' depends on axioms: [propext, Classical.choice, Quot.sound]")
        assert expected in log,root
    check_export('Original chunk 11, its soundness and exceptions','Closed11',ROOTS,'closed-',workers=3)
if __name__=='__main__':main()
