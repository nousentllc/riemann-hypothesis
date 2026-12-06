"""Plot measurements from the stock checker's own boot and process."""
import csv
from datetime import datetime
import json
from pathlib import Path
import os

HERE=Path(__file__).resolve().parent
RUN=HERE.parent
def collect_rows():
    receipts=RUN/'guest-evidence/receipts'
    begin=json.loads((receipts/'started.json').read_text())
    boot=json.loads((receipts/'preparing.json').read_text())['boot_id']
    start=datetime.fromisoformat(begin['utc'])
    rows=[]
    for line in (RUN/'guest-evidence/fault-samples.ndjson').read_text().splitlines():
        r=json.loads(line)
        c=r.get('checker') or {}
        if r.get('boot_id')!=boot or c.get('pid')!=begin['pid']:continue
        when=datetime.fromisoformat(r['utc'])
        offsets=[a['position_bytes'] for a in c.get('input_offsets',[]) if a['input_bytes']==begin['stream_bytes']]
        rows.append(dict(hours=(when-start).total_seconds()/3600,utc=r['utc'],rss_gib=c['memory_bytes']['VmRSS']/2**30,
            swap_gib=c['memory_bytes']['VmSwap']/2**30,host_available_gib=r['host']['memory_bytes']['MemAvailable']/2**30,
            read_gib=max(offsets)/2**30 if offsets else None,major_faults=c['majflt'],
            cpu_seconds=(c['utime_ticks']+c['stime_ticks'])/r['ticks_per_second']))
    if not rows:raise ValueError('No verified checker samples')
    with (HERE/'on-demand-observations.csv').open('w') as f:
        out=csv.DictWriter(f,fieldnames=list(rows[0]))
        out.writeheader()
        out.writerows(rows)
    return rows

def draw(rows):
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    fig,axes=plt.subplots(2,1,figsize=(7.05,5.2),sharex=True,constrained_layout=True)
    for ax,series in zip(axes,[(('read_gib','Proof file position','#26647d'),),
        (('rss_gib','Process resident','#26647d'),('host_available_gib','Host available','#718235'),('swap_gib','Process swapped','#ae5a36'))]):
        for key,title,color in series:
            x=[]; y=[]; last=None
            for row in rows:
                if last is not None and row['hours']-last>3/60:
                    x.append(float('nan'));y.append(float('nan'))
                x.append(row['hours']);v=row[key];y.append(float('nan') if v is None else v);last=row['hours']
            ax.plot(x,y,label=title,color=color,linewidth=1.5)
        ax.set_ylim(bottom=0)
        ax.grid(axis='y',alpha=.25)
        ax.spines[['top','right']].set_visible(False)
        ax.legend(frameon=False,loc='best',fontsize=8)
    axes[0].set_ylabel('GiB read position')
    axes[1].set_ylabel('GiB of memory')
    axes[1].set_xlabel('Hours since checker launch')
    dest=HERE/'on-demand-resources.pdf'
    fig.savefig(dest,metadata={'CreationDate':None,'ModDate':None})
    plt.close(fig)
if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--csv',type=Path)
    source=p.parse_args().csv
    if source:
        with source.open() as f:
            rows=[{k:(v if k=='utc' else float(v) if v else None) for k,v in row.items()} for row in csv.DictReader(f)]
    else:
        rows=collect_rows()
    draw(rows)
