"""Emit row witness data in bounded groups and the pinned checkChunk theorem."""
import csv
from pathlib import Path

def main():
    rows=list(csv.DictReader(Path('schedule.csv').open()))
    assert len(rows)==2400
    groups=[]
    deferred=[]
    for start in range(0,len(rows),200):
        light=start>=800
        source=['import Arithmetic' if light else 'import Schedule','namespace FM06.Dyadic','open LLS.Check',
                'set_option maxRecDepth 60000','set_option maxHeartbeats 10000000']
        for offset in range(start,start+200,10):
            a=100+offset
            values=[]
            for r in rows[offset:offset+10]:
                x=int(r['x'])
                values.append(f'({x},{(x**1024).bit_length()-1})')
            prefix='Arithmetic.' if light else ''
            source += [f'def rows{a} : List {prefix}Row := ['+', '.join(values)+']',
                       f'theorem verify{a} : {prefix}walk {a} rows{a} = true := by decide +kernel']
            proof=f'((walk_bridge {a} rows{a}).trans verify{a})' if light else f'verify{a}'
            (deferred if light else source).append(f'theorem span{a} : Span {a} {a+10} := walk_sound _ _ {proof}')
        chain=f'span{100+start}'
        for i in range(110+start,300+start,10):
            chain=f'merge ({chain}) span{i}'
        (deferred if light else source).append(f'theorem batch{start} : Span {100+start} {300+start} := {chain}')
        source.append('end FM06.Dyadic')
        Path(f'Rows{start}.lean').write_text('\n'.join(source)+'\n')
        groups.append(start)
    chain='batch0'
    for i in groups[1:]:
        chain=f'merge ({chain}) batch{i}'
    source=[f'import Rows{i}' for i in groups]+['namespace FM06.Dyadic','open LLS.Check','set_option exponentiation.threshold 4096',
        'theorem walk_bridge (a : Nat) (xs : List Row) : walk a xs = Arithmetic.walk a xs := by',
        '  induction xs generalizing a with',
        '  | nil => rfl',
        '  | cons r rs ih =>',
        '    exact congrArg₂ Bool.and (show valid a r = Arithmetic.valid a r from rfl) (ih (a+1))', *deferred,
        f'theorem scheduled : Span 100 2500 := {chain}',
        'theorem chunk14 : checkChunk 64 0 (2^100) (2^2500) = true := by',
        '  unfold checkChunk',
        '  rw [Bool.and_eq_true]',
        '  exact ⟨by decide +kernel, dyadic_go 2400 100 _ (by decide +kernel) scheduled⟩',
        'theorem scheduled_sound : ∀ q : Nat, 2^100 ≤ q → q < 2^2500 → LLS.Good2 q := checkChunk_sound chunk14',
        '#check chunk14','#print axioms chunk14','#print axioms scheduled_sound','end FM06.Dyadic']
    Path('OriginalSchedule.lean').write_text('\n'.join(source)+'\n')
if __name__=='__main__':
    main()
