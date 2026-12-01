"""Compile and independently replay the complete replacement for upstream chunk 12."""
from pathlib import Path
from run_primary import run,check_export


def main():
    run('full-chunk','1200','lean','-o','FullChunk.olean','FullChunk.lean')
    names=['W03Uniform.Chunk12.'+n for n in ('remaining_ok','chunk12_ok','chunk12_sound')]
    log=Path('full-chunk.log').read_text()
    for name in names:
        assert f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" in log,name
    check_export('full-chunk12','FullChunk',names,'full-')


if __name__=='__main__':main()
