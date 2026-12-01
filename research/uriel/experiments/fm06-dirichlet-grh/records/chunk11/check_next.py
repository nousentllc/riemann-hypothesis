"""Check the isolated generation obligations observed in the next field."""
from pathlib import Path
import json
from run_primary import run,check_export
def main():
    run('NextLifts','1800','lean','-o','NextLifts.olean','NextLifts.lean')
    data=json.loads(Path('chunk10-frontier.json').read_text())
    roots=[f"FM06.C10Pilot.Q{r['q']}.fallback" for r in data['exceptions']]
    assert len(roots)==22 and len(set(roots))==22
    log=Path('NextLifts.log').read_text()
    for name in roots:assert f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" in log,name
    check_export('Chunk 10 individual generation obligations','NextLifts',roots,'pilot-',workers=1)
if __name__=='__main__':main()
