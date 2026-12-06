"""Plot physical compressed-memory use alongside the active worker's resident and swapped pages."""
import argparse
import csv
from datetime import datetime
from pathlib import Path

HERE=Path(__file__).resolve().parent
GIB=1<<30


def draw(data, start_utc, out):
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    start=datetime.fromisoformat(start_utc)
    with data.open() as handle:
        rows=[r for r in csv.DictReader(handle) if r['target']=='three-axiom.ndjson' and r['worker']=='leanchecker']
    if len(rows)<2:raise ValueError('Insufficient samples for the stock-checker figure')
    hours=[(datetime.fromisoformat(r['utc'])-start).total_seconds()/3600 for r in rows]
    def vals(key,unit=GIB):
        return [float(r[key])/unit if r[key] else float('nan') for r in rows]
    fig,axes=plt.subplots(2,1,figsize=(7,5.5),sharex=True,constrained_layout=True)
    for key,title,color in [('rss_bytes','Stock process resident','#26647d'),('worker_swap_bytes','Stock process swapped','#a3532b'),
                            ('host_available_bytes','Host available','#58783e')]:
        axes[0].plot(hours,vals(key),label=title,color=color,linewidth=1.4)
    for key,title,color in [('compressed_swap_logical_bytes','Logical pages in zram','#76619a'),
                            ('compressed_swap_physical_bytes','Physical RAM used by zram','#26647d'),
                            ('disk_swap_used_bytes','Swap on the boot disk','#a3532b')]:
        axes[1].plot(hours,vals(key),label=title,color=color,linewidth=1.4)
    for a in axes:
        a.set_ylim(bottom=0)
        a.set_ylabel('GiB')
        a.spines[['top','right']].set_visible(False)
        a.grid(axis='y',alpha=.23)
        a.legend(loc='best',fontsize=8,frameon=False)
    axes[1].set_xlabel('Hours since stock Lean started checking the two-root export')
    fig.savefig(out,metadata={'Title':'Memory during the two-root Bach and Miller stock replay','CreationDate':None,'ModDate':None})
    plt.close(fig)


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('csv',type=Path)
    p.add_argument('start_utc')
    p.add_argument('output',type=Path)
    args=p.parse_args()
    draw(args.csv,args.start_utc,args.output)
