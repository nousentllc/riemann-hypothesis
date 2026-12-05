"""Complete setup of the newly allocated, still empty overflow device after zstd failed."""
from pathlib import Path
import json
import subprocess
from watch_compressed_swap import GIB, REC, sample


def main():
    before=sample()
    z=before["devices"]["zram0"]
    p=Path("/sys/block/zram1")
    numbers=list(map(int,(p/"mm_stat").read_text().split()))
    if not (REC/"pure-stock-started.json").exists() or (REC/"pure-stock-verdict.json").exists():
        raise ValueError("Unexpected checker state")
    if (REC/"zram-extension.json").exists():
        raise ValueError("Overflow already recorded")
    if int((p/"disksize").read_text())!=96*GIB or any(numbers[:3]) or list((p/"holders").iterdir()):
        raise ValueError("Overflow device differs from the empty device allocated by this run")
    if "/dev/zram1" in Path("/proc/swaps").read_text()+Path("/proc/self/mountinfo").read_text():
        raise ValueError("Device already in use")
    if subprocess.run(["blkid","-p","/dev/zram1"],capture_output=True).returncode!=2:
        raise ValueError("Device has an existing signature or could not be inspected")
    codec=(p/"comp_algorithm").read_text().split("[")[1].split("]")[0]
    if codec!="lz4" or z["original_bytes"]<100*GIB or z["physical_bytes"]*2>z["original_bytes"]:
        raise ValueError("Original activation criterion or fallback codec differs")
    subprocess.run(["mkswap","/dev/zram1"],check=True,stdout=subprocess.DEVNULL)
    subprocess.run(["swapon","-p","90","/dev/zram1"],check=True)
    row=next(line.split() for line in Path("/proc/swaps").read_text().splitlines() if line.startswith("/dev/zram1 "))
    if int(row[-1])!=90:raise ValueError("Swap priority differs")
    event=dict(method="second compressed swap device on the same VM",before=before,after=sample(),priority=90,
               algorithm=codec,requested_algorithm="zstd",initial_error="zram: Cannot initialise zstd compressing backend",
               incremental_ratio=z["original_bytes"]/z["physical_bytes"])
    dest=REC/"zram-extension.tmp"
    dest.write_text(json.dumps(event,indent=2)+"\n")
    dest.replace(REC/"zram-extension.json")
    print(json.dumps(event))
if __name__=="__main__":main()
