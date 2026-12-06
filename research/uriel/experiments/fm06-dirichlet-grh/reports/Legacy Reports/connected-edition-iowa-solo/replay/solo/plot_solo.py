"""Draw resource use versus monotonic checker time from the public progress observations."""
import argparse
from datetime import datetime, timezone
import json
from pathlib import Path

GIB=1<<30


def plot(progress,output):
    rows=[(r["wall_seconds"],r["measurement"]) for r in progress
          if "VmRSS_bytes" in r["measurement"] and "MemAvailable_bytes" in r["measurement"]]
    if len(rows)<4 or rows[-1][0]-rows[0][0]<180:
        return False
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    matplotlib.rcParams.update({"font.size":8,"font.family":"DejaVu Sans","pdf.fonttype":42})
    fig,(mem,cpu)=plt.subplots(2,1,sharex=True,figsize=(6.55,3.45),height_ratios=[2,1])
    x=[t/3600 for t,_ in rows]
    for field,color,label in (("VmRSS_bytes","#303f78","Checker RSS"),("MemAvailable_bytes","#22705b","Host available"),
                             ("VmSwap_bytes","#af5726","Checker swap")):
        coordinates=[(t/3600,v[field]/GIB) for t,v in rows if field in v]
        if coordinates:
            mem.plot(*zip(*coordinates),color=color,label=label,linewidth=1.2)
    mem.set_ylabel("Memory (GiB)")
    mem.set_ylim(bottom=0)
    mem.legend(ncol=3,loc="upper right",frameon=False,fontsize=7)
    durations=[]; rates=[]
    for (t0,v0),(t1,v1) in zip(rows,rows[1:]):
        if t1>t0 and "cpu_seconds_sampled" in v0 and "cpu_seconds_sampled" in v1:
            durations.append((t1+t0)/7200)
            rates.append((v1["cpu_seconds_sampled"]-v0["cpu_seconds_sampled"])/(t1-t0))
    if rates:
        cpu.plot(durations,rates,color="#423a65",linewidth=.9)
    cpu.set_ylim(bottom=0)
    cpu.set_ylabel("CPU s / wall s")
    cpu.set_xlabel("Hours since checker launch")
    for ax in (mem,cpu):
        ax.grid(axis="y",color="#d4d8dd",linewidth=.4)
        ax.spines["top"].set_visible(False)
        ax.spines["right"].set_visible(False)
        ax.tick_params(width=.5,length=3)
    if x[-1]>0:
        cpu.set_xlim(0,x[-1])
    fig.tight_layout(pad=.45,h_pad=.75)
    date=datetime(2026,12,4,tzinfo=timezone.utc)
    fig.savefig(output,metadata={"Title":"Solo stock Lean process resource observations","CreationDate":date,"ModDate":date})
    plt.close(fig)
    return True


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("evidence",type=Path)
    parser.add_argument("output",type=Path)
    a=parser.parse_args()
    if not plot(json.loads(a.evidence.read_bytes())["solo"]["progress"],a.output):
        parser.exit(1,"Fewer than four full observations spanning three minutes.\n")
