"""Validate the Lean closure and replay the cover and every endpoint threshold."""
import csv
from pathlib import Path
from run_primary import check_export

def main():
    names=['whole','extended']+['threshold'+r['left_exponent'] for r in csv.DictReader(Path('cover.csv').open())]
    roots=['FM06.Dyadic.'+name for name in names]
    log=Path('Cover.log').read_text()
    for root in roots:
        assert f"'{root}' depends on axioms: [propext, Classical.choice, Quot.sound]" in log,root
    check_export('dyadic cover and exact thresholds','Cover',roots,'cover-')
if __name__=='__main__':
    main()
