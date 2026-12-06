"""Reconstruct the active call and draw the RSS series from the checked guest logs."""
import csv
import hashlib
import json
import subprocess
import sys
from pathlib import Path

from analyze import read_samples, last_marker

ROOT = Path(__file__).resolve().parent
RAW = ROOT / 'results'
PUBLIC = ROOT / 'evidence'
TARGET = 'GlobalTheory.CompanionTheory.SegFine2.not_isSubquotient_dec'


def save_json(name, data):
    (PUBLIC / name).write_text(json.dumps(data, indent=2, allow_nan=False) + '\n')


def rerun(script, *args):
    return json.loads(subprocess.check_output([sys.executable, str(ROOT / script), *map(str, args)]))


def main():
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt

    PUBLIC.mkdir(exist_ok=True)
    for line in (ROOT / 'CHECKED-LOGS.sha256').read_text().splitlines():
        digest, name = line.split('  ', 1)
        if hashlib.sha256((RAW / name).read_bytes()).hexdigest() != digest:
            raise ValueError(f'Guest digest differs for {name}')
    check = rerun('verify_events.py', RAW / 'events.ndjson')
    analysis = rerun('analyze.py', RAW)
    fits = rerun('fit_trace.py', RAW)
    for name, value in [('event-order.json', check), ('memory-analysis.json', analysis), ('phase-fits.json', fits)]:
        save_json(name, value)
    gain = next(window for window in analysis['largest_rss_gains_at_unchanged_offset']
                if (window['first_event'] or {}).get('phase') == 'enter')
    if not gain['same_flushed_offset'] or gain['first_event']['phase'] != 'enter':
        raise ValueError('Largest increase is not bracketed by one open entry')
    names = gain['first_event']['names']
    if names != [TARGET] or gain['last_event'] != gain['first_event']:
        raise ValueError('The largest observed increase belongs to a different event; review the trace')
    rows = read_samples(RAW / 'samples.csv')
    first, last = gain['first'], gain['last']
    i = next(i for i, row in enumerate(rows) if row['utc'] == first['utc'])
    pre = rows[i-1] if i else None
    offset = first['lo']
    # Read the recorded marker up to the boundary independently of the time fit.
    with (RAW / 'events.ndjson').open('rb') as f:
        assert last_marker(f, offset) == gain['first_event']
    window = [r for r in rows if first['cpu'] <= r['cpu'] <= last['cpu']]
    assert all(r['lo'] == r['hi'] == offset for r in window)
    with (RAW / 'samples.csv').open() as raw:
        rawrows = list(csv.DictReader(raw))
    trace = dict(declaration=TARGET, entry=gain['first_event'], window_samples=len(window),
                 first=first,last=last,preceding_sample=pre,rate_mib_per_cpu_s=gain['rate_mib_per_cpu_s'],
                 max_major_faults=max(int(r['major_faults']) for r in rawrows),
                 max_swap_bytes=max(int(r['swap_bytes']) for r in rawrows),
                 event_log_sha256=hashlib.sha256((RAW/'events.ndjson').read_bytes()).hexdigest(),
                 sample_log_sha256=hashlib.sha256((RAW/'samples.csv').read_bytes()).hexdigest(),
                 exit=json.loads((RAW/'exit.json').read_text()), samples=len(rows),
                 final_open_names=(check['pending_entry'] or {}).get('names'))
    markers = []
    for f in fits['fits']:
        if 'fast_mib_per_cpu_s' in f:
            for key in ('ramp_cpu_bracket','switch_cpu_bracket'):
                bracket=f[key]
                markers.append((bracket['unchanged_offset'], bracket['first_marker']['names']))
    trace['all_fitted_transition_brackets_inside_target'] = bool(markers) and all(x and y == names for x,y in markers)
    save_json('declaration-result.json', trace)
    fit = next((v for v in fits['fits'] if 'fast_mib_per_cpu_s' in v), None)
    fig, axes = plt.subplots(1,2,figsize=(11.3,4.2),width_ratios=(1.13,1))
    for ax in axes:
        ax.plot([r['cpu'] for r in rows],[r['rss'] for r in rows],linewidth=1.2,color='#1d4f70')
        ax.axvspan(first['cpu'],last['cpu'],color='#e3b34f',alpha=.15)
        ax.axvline(first['cpu'],color='#9c6326',lw=1,ls='--')
        ax.set_xlabel('Process CPU seconds (user + system)')
        ax.grid(axis='y',alpha=.25)
    axes[0].set_ylabel('Process resident memory (GiB)')
    axes[0].set_title('Complete recorded run',loc='left')
    axes[1].set_title('While the named declaration was active',loc='left')
    axes[1].set_xlim(first['cpu']-80,last['cpu']+25)
    axes[1].set_ylim(first['rss']-2,last['rss']+2)
    if fit:
        for key in ('ramp_cpu','switch_cpu'):
            axes[1].axvline(fit[key],color='#4e6547',lw=.9,ls=':')
    fig.tight_layout()
    fig.savefig(PUBLIC/'provider-rss.png',dpi=180)
    print(json.dumps(dict(samples=len(rows), window_samples=len(window), first=first, last=last,
                          identified=names, fits=[{k:v for k,v in f.items() if 'bracket' not in k} for f in fits['fits']]),
                     indent=2))


if __name__ == '__main__':
    main()
