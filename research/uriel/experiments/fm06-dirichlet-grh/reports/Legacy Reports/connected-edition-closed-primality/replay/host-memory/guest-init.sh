#!/bin/sh
export PATH=/bin:/sbin:/usr/bin:/usr/sbin
mount -t proc proc /proc
mount -t sysfs sysfs /sys
mount -t devtmpfs devtmpfs /dev
mkdir -p /tmp
exec >/dev/hvc0 2>&1
finish() { echo "END_FM06 $1"; sync; poweroff -f; sleep 60; }
set -eu
trap 'finish FAILED' EXIT
uname -a
cat /proc/cmdline
grep -E 'MemTotal|SwapTotal|Hugepagesize' /proc/meminfo
grep -m1 KernelPageSize /proc/self/smaps
export LD_LIBRARY_PATH=/study/lib/lean:/study/lib
export MIMALLOC_GENERIC_COLLECT=1000000 LEAN_NUM_THREADS=1 LC_ALL=C
thp=/sys/kernel/mm/transparent_hugepage
cat "$thp/enabled" "$thp/defrag"
pmd=$(( $(cat "$thp/hpage_pmd_size") / 1024 ))
for file in "$thp"/hugepages-*kB/enabled; do
    [ -e "$file" ] || continue
    case "$file" in *"/hugepages-${pmd}kB/enabled") echo inherit > "$file" ;; *) echo never > "$file" ;; esac
    echo "$file $(cat "$file")"
done
echo "WARM $(sha256sum /study/proof.ndjson)"
sha256sum /study/bin/leanchecker
run=0
for policy in always never never always; do
    run=$((run+1))
    echo "$policy" > "$thp/enabled"
    echo "RUN $run $policy $(cat "$thp/enabled")"
    grep -E '^thp_(fault_alloc|collapse_alloc|split_pmd) ' /proc/vmstat
    rm -f /tmp/child
    /study/time -f 'USAGE %e %U %S %M %F %R %x' /bin/sh -c 'echo $$ > /tmp/child; exec /study/bin/leanchecker --from-export /study/proof.ndjson' &
    timer=$!
    while [ ! -s /tmp/child ] && kill -0 "$timer" 2>/dev/null; do sleep 1; done
    pid=$(cat /tmp/child)
    while [ -r "/proc/$pid/smaps_rollup" ]; do
        awk '/^(Rss|AnonHugePages):/ {printf "%s=%s ",$1,$2} END {print ""}' "/proc/$pid/smaps_rollup" 2>/dev/null || true
        sleep 1
    done
    wait "$timer"
    grep -E '^thp_(fault_alloc|collapse_alloc|split_pmd) ' /proc/vmstat
    echo "END_RUN $run"
done
echo "AFTER $(sha256sum /study/proof.ndjson)"
trap - EXIT
finish SUCCESS
