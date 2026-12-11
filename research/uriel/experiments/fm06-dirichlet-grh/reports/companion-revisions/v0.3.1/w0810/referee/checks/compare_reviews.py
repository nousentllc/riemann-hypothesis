"""Compare prior exact and Batch 2 outputs with the separate full-cap control.

Arguments: independent-census.json, v0.3.0 exact-review directory,
pinned Batch 2 transport.json, rerun Batch 2 transport output.
"""
from fractions import Fraction as Q
import json
from pathlib import Path
import sys

current, exact, prior, rerun = map(Path, sys.argv[1:])
data = json.loads(current.read_text())
bench = json.loads(prior.read_text())
fresh = json.loads(rerun.read_text())
bench.pop('elapsed_s')
fresh.pop('elapsed_s')
assert bench == fresh

models = ('fair', 'legacy', 'pooled', 'magnitude')
cells = 0
for name in ('exact-predictions.json', 'posthoc-origin-diagnostic.json'):
    for row in json.loads((exact/name).read_text()):
        p = str(row['cutoff'])
        k = {'previously_present':'previous','new_conductors':'new'}.get(row.get('origin'),'all')
        for name,rec in zip(models,row['predictions']):
            assert Q(data['models'][p][k][name]['exact']) == Q(int(rec['numerator']),int(rec['denominator']))
            cells += 1
errors = []
for row in bench['results']:
    p = str(row['cutoff'])
    for label,stats in row['support'].items():
        k = 'previous' if label=='old' else label
        obs = (data['census']['3'][p] if k=='all' else data['support'][p][k])
        for a,b in [('characters','distinct_characters'),('incidences','observed'),
                    ('distinct_moduli','distinct_moduli')]:
            assert obs[a] == stats[b]
        for name,val in zip(('pooled','magnitude','char_domain_pooled','char_domain_magnitude'),
                            stats['predictions']):
            delta = abs(data['models'][p][k][name]['decimal'] - val)
            assert delta < 2e-6
            errors.append(delta)
print(json.dumps({'status':'PASS', 'exact_frozen_and_subgroup_cells_compared':cells,
    'pinned_batch2_rerun_matches_excluding_elapsed_seconds':True,
    'batch2_aggregate_and_subgroup_prediction_cells_compared':len(errors),
    'maximum_difference_from_batch2_binary64':max(errors)},indent=2))
