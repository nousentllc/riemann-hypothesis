#!/usr/bin/env python3
"""Exercise real cgroup success, timeout and group-OOM before producer recovery."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import time
import resource_guard as guard


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('out',type=Path)
    parser.add_argument('--prefix',required=True)
    args=parser.parse_args()
    args.out.mkdir(parents=True,exist_ok=True)
    helper=Path(__file__).with_name('resource_guard.py')
    cases=[('success',['/usr/bin/python3','-c','print("RESOURCE_CONTROL_SUCCESS")'],0),
           ('timeout',['/usr/bin/timeout','-k','1','1','/usr/bin/python3','-c','import time; time.sleep(30)'],124),
           ('oom',['/usr/bin/python3','-c','a=bytearray(256*1024*1024); a[::4096]=b"x"*(len(a)//4096); print(len(a))'],'oom-kill')]
    rows=[]
    for label,cmd,expected in cases:
        out=(args.out/label).resolve()
        unit=f'fm06-grh-{args.prefix}-{label}.service'
        launch=[sys.executable,str(helper),'start','--out',str(out),'--unit',unit,'--cwd',str(args.out.resolve()),
                '--kernel-log',str(out/'kernel.log'),'--resource-log',str(out/'resource.log'),
                '--memory-high',str((64 if label=='oom' else 48)*1024**2),'--memory-max',str(64*1024**2),'--swap-max','0',
                '--cpu-percent','100','--tasks-max','16','--runtime-seconds','30','--',*cmd]
        try:
            subprocess.run(launch,check=True,timeout=35)
            deadline=time.monotonic()+30
            while True:
                state=json.loads((out/'state.json').read_text())
                snap=guard.snapshot(state)
                guard.save_checkpoint(out,snap)
                if guard.terminal(snap['properties']):break
                guard.require(time.monotonic()<deadline,'live control did not terminate')
                time.sleep(.2)
            props=snap['properties']
            worker=json.loads((out/'worker-status.json').read_text()) if (out/'worker-status.json').exists() else {}
            if expected=='oom-kill':
                guard.require(props.get('Result')=='oom-kill','cgroup OOM did not remain isolated and observable')
            else:
                guard.require(worker.get('exit_code')==expected,'unexpected controlled child exit')
                guard.require(props.get('ExecMainStatus')==str(expected),'service did not retain child exit')
            rows.append({'case':label,'status':'PASS','expected':expected,'properties':props,'worker':worker})
        finally:
            if (out/'state.json').exists():
                guard.cleanup(argparse.Namespace(out=out))
    verdict={'status':'PASS','scope':'three small live resource-control experiments only; no Lean theorem acceptance','cases':rows}
    guard.write_json(args.out/'LIVE-CONTROLS.json',verdict)
    print(json.dumps(verdict,indent=2))


if __name__=='__main__':
    main()
