# Instrumented literal GRH composition retry

## Scientific target and unchanged inputs

This is a resource-instrumented execution of the original `W14WaveBGRHGlobal.lean`.
The four theorem bodies, three imports, seven individual type/axiom readbacks,
analytic-input pin, recovery helpers and `audit_join.py` are byte-identical to
research checkpoint `0854b7ccf9a9111b6943f57d755621e715acddcb`. The final accepted
type would retain exactly `MiddlePremises` and
`Erdos985.DirichletLNonvanishingRightOfHalf`. There is no new axiom, GRH provider,
middle-cell proof, collective substitute for individual audits, or independent
replay in this protocol.

The inherited full100 producer identities and compiler/Mathlib/source pins are
unchanged. The bridge is freshly rebuilt before producer recovery. Only the final
heavy compiler invocation gains `-j 2`; the pinned Lean CLI documents this as the
worker-thread option. Acceptance still requires the original resource exit-zero,
compiled-object, exact-type, and standard-three-axiom audit for all seven targets.

## Evidence motivating the execution change

Accepted finite-plus-tail run `48528784090` measured 8:16.64, maximum RSS
11,034,968 KiB, 1,443,174 major page faults, and 22% reported CPU utilization for
its whole new import/compile. Those measurements include importing the environment;
they do not isolate elaboration or identify a cause of another run's failure.

Run `48535167521` ended with GitHub's annotation that the hosted runner lost
communication. It retained no final compiler/resource/object/cleanup verdict and
no artifact. Its underlying cause remains undetermined. Memory pressure, storage
pressure, and unrelated host/communication failure are competing possibilities;
the evidence does not justify a numerical posterior or an OOM diagnosis.

## Bounded process and independently retained observations

| Control | Value / exact behavior |
| --- | --- |
| Job limit | 90 minutes including source setup, recovery, compilation and preservation |
| Lean workers | 2 (`-j 2`) |
| Compiler bound | GNU timeout 1,200 seconds, then at most 15 seconds before SIGKILL |
| Outer service bound | systemd `RuntimeMaxSec=1235`, `TimeoutStopSec=15` |
| Memory pressure boundary | `MemoryHigh=12 GiB`, `MemoryMax=13 GiB` |
| Swap boundary | `MemorySwapMax=4 GiB` within the existing 24 GiB swap setup |
| CPU / tasks | `CPUQuota=200%`, `TasksMax=128`, nice value 10 |
| Process containment | Unique `fm06-grh-RUN-ATTEMPT.service`; `KillMode=control-group`; `OOMPolicy=kill` |
| Telemetry | Every five seconds: cgroup counters, selected per-process statistics, global memory/pressure/VM counters, disk free space, and kernel-log size |
| Live heartbeat | Every thirty seconds with elapsed time, memory, swap and output progress |
| Host guard | Stop this service below 512 MiB available RAM, below 1 GiB for three observations, below 2 GiB free disk, or past the independent wall guard |
| Early preservation | Upload a bridge/resource-control checkpoint, then a producer-identity checkpoint, before the heavy compiler starts |
| During compilation | Six sequential 200-second observation windows, each followed by a distinct telemetry artifact upload; finished services return immediately in later windows |

These are engineering bounds selected for a controlled experiment. They do not
establish that the combined environment fits in 13 GiB, or guarantee acceptance.
Cgroup memory accounting includes charged cache and is distinct from GNU time's
process maximum RSS. Reaching a resource bound remains an operational failure,
not a false Lean verdict.

`guarded_worker.py` initially waits behind a file gate. The host must read back
the actual memory/high/swap/CPU/PID values, service user/group, whole-group
termination mode and `memory.oom.group=1` before opening that gate. If the service
manager or unified controllers are unavailable, the compiler is never launched.
No fallback runs it outside this boundary. The worker inherits only the recorded
executable/search paths and required Lean variables; no GitHub token is forwarded.

GNU time runs inside the controlled service around the actual `lake env lean`
command. Its original resource format remains the audit input. The host process
verdict separately requires a normal service exit, a completed zero-exit worker,
the verified-limit receipt and no host-guard stop. The unchanged theorem auditor
is called only after that process verdict passes.

Each early archive labels its scope as compatibility/recovery evidence, with
`full_global_acceptance: false`. Each telemetry archive contains the observations
available at that window, a bounded tail of compiler output, and any current
resource record. Loss of a later runner does not erase an already uploaded
checkpoint. The final full artifact still preserves the exact accepted inputs,
new compiled object if produced, original seven-root audit, final resources and
cleanup result.

## Controls and cleanup

Eight local controls exercise changed/missing resource readbacks, service identity,
user/group mismatch, forbidden unit names, host-memory parsing, terminal-state
interpretation, actual child execution behind a valid gate, rejection of an invalid
gate before execution, and rejection of unsupported process success. They are run
with normal and optimized Python. These are engineering controls only.

Before any 100-batch recovery, the hosted job must additionally pass three small
real service/cgroup controls: successful execution, an intentionally bounded
timeout, and an intentionally contained 64 MiB group-OOM case. The latter verifies
isolation and an observable `oom-kill` service result; it makes no claim about the
cause of the older failed Lean run. No Lean acceptance follows from these controls.

Final cleanup first stops only this attempt's validated unit and verifies it is
terminal. It then runs the already accepted safe Btrfs/loop/swap helper unchanged.
An inability to stop the service prevents ordinary cleanup from proceeding. There
is no force/lazy unmount and no arbitrary holder process is killed.

## Primary implementation references

- [Pinned Lean CLI](https://github.com/leanprover/lean4/blob/eb6cafb7290e8bd5f2937522d8d804f58f02bafc/src/Lean/Shell.lean).
- [systemd-run](https://www.freedesktop.org/software/systemd/man/latest/systemd-run.html): transient service execution and retained service state.
- [systemd resource controls](https://www.freedesktop.org/software/systemd/man/latest/systemd.resource-control.html): kernel memory, swap and CPU boundaries.
- [systemd service OOM policy](https://www.freedesktop.org/software/systemd/man/latest/systemd.service.html#OOMPolicy=): whole-group kill policy and `memory.oom.group`.

No hosted result is asserted by this source packet. The next run's actual terminal
receipts determine whether it adds K acceptance, a resource-bound result, or a
different operational failure.
