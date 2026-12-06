"""Repeat the numerical checks using the public samples and declaration context."""
import json
from math import isclose
from pathlib import Path

from analyze import read_samples
from fit_trace import fit

ROOT = Path(__file__).resolve().parent


def load(name):
    return json.loads((ROOT / name).read_text())


def main():
    result = load('declaration-result.json')
    order = load('event-order.json')
    context = (ROOT / 'entry-context.ndjson').read_bytes().splitlines(keepends=True)
    if json.loads(context[-1]) != result['entry']:
        raise ValueError('Final context event differs from the recorded entry')
    rows = read_samples(ROOT / 'samples.csv')
    end = order['pending_entry']['offset'] + len(context[-1])
    window = [r for r in rows if result['first']['cpu'] <= r['cpu'] <= result['last']['cpu']]
    if not (len(window) == result['window_samples'] and window[0] == result['first']
            and window[-1] == result['last'] and all(r['lo'] == r['hi'] == end for r in window)):
        raise ValueError('Paired samples disagree with the call boundaries')
    model = load('phase-fits.json')
    series = [r for r in rows if r['cpu'] > model['fit_floor_cpu_s']]
    for expected in model['fits']:
        actual = fit(series, expected['spacing_cpu_s'])
        for k in ('plateau_gib', 'ramp_cpu', 'switch_cpu', 'slow_mib_per_cpu_s', 'fast_mib_per_cpu_s', 'rms_gib'):
            if not isclose(actual[k], expected[k], rel_tol=1e-7, abs_tol=1e-6):
                raise ValueError('Numerical fit differs at '+k)
    print(f"Verified {len(rows)} samples, {len(window)} paired with the active call, and {len(model['fits'])} curve fits.")


if __name__ == '__main__':
    main()
