"""Assemble already checked rows and recheck the original upstream field."""
from pathlib import Path
from run_primary import check_export, run

def main():
    run('OriginalSchedule','600','lean','-o','OriginalSchedule.olean','OriginalSchedule.lean')
    names=['FM06.Dyadic.chunk14','FM06.Dyadic.scheduled_sound']
    for name in names:
        assert f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" in Path('OriginalSchedule.log').read_text()
    check_export('original 2400-block field','OriginalSchedule',names,'schedule-',workers=3)
if __name__=='__main__':
    main()
