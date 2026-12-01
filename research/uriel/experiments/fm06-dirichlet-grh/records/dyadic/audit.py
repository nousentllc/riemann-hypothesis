"""Cross-check the upstream executable and find the shortest dyadic path in the tested window."""
import csv
import json
from pathlib import Path
from explore import row

def main():
    rows=list(csv.DictReader(Path('schedule.csv').open()))
    obs=list(csv.reader(Path('Observe.log').open()))
    assert len(rows)==len(obs)==2400
    far={}
    for i,(item,observed) in enumerate(zip(rows,obs),100):
        assert int(item['left_exponent'])==i
        assert observed==[str(i),item['x'],'true','true','true']
        assert int(item['margin_numerator'])>0 and int(item['margin_denominator'])>0
        far[i]=int(item['last_passing_dyadic_exponent'])
    # For any fixed left exponent, positive slope makes its targets a contiguous prefix.
    # Union every reachable prefix at every layer, without assuming monotonicity in the anchor.
    frontier=[100]
    while frontier[-1]<2500:
        nxt=min(2500,max(far[i] for i in range(100,frontier[-1]+1)))
        assert nxt>frontier[-1]
        frontier.append(nxt)
    cover=list(csv.DictReader(Path('cover.csv').open()))
    assert [100]+[int(r['right_exponent']) for r in cover]==frontier
    result={'scheduled_rows_compared':len(rows),'start':100,'target':2500,
            'reachable_max_exponent_by_block_count':frontier,'minimum_blocks_in_tested_dyadic_class':len(frontier)-1,
            'exact_scheduled_smallest_margin_at':min(range(100,2500),key=lambda i:row(i)[2](i+1)),
            'x_min':int(rows[0]['x']),'x_max':int(rows[-1]['x'])}
    Path('audit.json').write_text(json.dumps(result,indent=2)+'\n')
    print(result)
if __name__=='__main__':
    main()
