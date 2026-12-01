"""Replay closed runs and the residual implication on the original chunk statement."""
from pathlib import Path
import json
from run_primary import run,check_export


def main():
    number=len(json.loads(Path('chunk-plan.json').read_text())['runs'])
    run('chunk-progress-final','1200','lean','-o','ChunkProgress.olean','ChunkProgress.lean')
    prefix='W03Uniform.Chunk12.'
    names=[prefix+s for s in ['ready_ok','reduced']+[f'run{j}_{t}' for j in range(number) for t in ('ok','sound')]]
    log=Path('chunk-progress-final.log').read_text()
    for name in names:
        assert f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" in log,name
    check_export('chunk12-uniform-runs','ChunkProgress',names,'progress-')


if __name__=='__main__':main()
