def main():
    import argparse,json,os,pathlib,resource,subprocess,time
    p=argparse.ArgumentParser();p.add_argument('--name',required=True);p.add_argument('--cwd',required=True);p.add_argument('--timeout',type=int,default=600);p.add_argument('command',nargs=argparse.REMAINDER)
    a=p.parse_args(); command=a.command[1:] if a.command[:1]==['--'] else a.command
    root=pathlib.Path(__file__).resolve().parents[5]; logs=pathlib.Path(__file__).resolve().parents[1]/'logs'
    env=dict(os.environ); env['PATH']=str(root/'private_sources/lean-4.36.0-darwin_aarch64/bin')+os.pathsep+env['PATH']
    env['XDG_CACHE_HOME']=str(root/'private_sources/cache');env['LEAN_NUM_THREADS']='2'
    t=time.monotonic();r0=resource.getrusage(resource.RUSAGE_CHILDREN)
    row={'command':command,'cwd':a.cwd,'timeout_seconds':a.timeout,'toolchain':'leanprover/lean4:v4.36.0','platform':os.uname().sysname}
    with (logs/(a.name+'.log')).open('w') as f:
        proc=subprocess.Popen(command,cwd=a.cwd,stdout=f,stderr=subprocess.STDOUT,env=env,start_new_session=True)
        try: row['exit_code']=proc.wait(timeout=a.timeout);row['status']='passed' if row['exit_code']==0 else 'failed'
        except subprocess.TimeoutExpired:
            import signal
            os.killpg(proc.pid,signal.SIGTERM)
            try: proc.wait(timeout=5)
            except subprocess.TimeoutExpired: os.killpg(proc.pid,signal.SIGKILL);proc.wait()
            row['status']='timeout';row['exit_code']=proc.returncode
    r1=resource.getrusage(resource.RUSAGE_CHILDREN)
    measured_cpu=r1.ru_utime+r1.ru_stime-r0.ru_utime-r0.ru_stime
    row.update(wall_seconds=time.monotonic()-t,core_seconds=measured_cpu if row['exit_code']==0 else None,child_cpu_lower_bound_seconds=measured_cpu,maxrss_bytes=r1.ru_maxrss,measurement_note='Concurrent engineering run; timed-out/killed descendants are not fully accounted by wait4; no matched-compute inference')
    (logs/(a.name+'.json')).write_text(json.dumps(row,indent=2)+'\n');print(json.dumps(row))

if __name__=='__main__':
    main()
