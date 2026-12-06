# Does enabling transparent huge pages change stock Lean's peak RAM?

The paired intervention replays one 199,751,897-byte Grothendieck–Messing proof four times, in the order always, never, never, always. Each process is a fresh, single-threaded stock Lean 4.36.0 checker with MIMALLOC_GENERIC_COLLECT=1000000. The same boot, input, kernel and checker serve all four runs. The guest uses two vCPUs, 3 GiB of RAM and no swap, network device or writable disk. The script fixes the PMD policy to inherit the top-level setting, records all supported sizes, and keeps defragmentation policy fixed. The first checksum warms the proof. GNU time reports peak RSS and the shell samples the process’s anonymous huge pages. The final checksum identifies the input again.

Use the Linux AArch64 release of Lean 4.36.0, the Debian trixie arm64 installer’s kernel and initrd, and Debian GNU time 1.9-0.2 for arm64. Place the archives and the separately extracted checker and libraries in a private directory. pack_guest.py validates the exact input digests. The 199.75 MB proof is reproduced by the preceding edition’s matched-export experiment. Pack, boot and read the serial console on an Apple Silicon Mac with Apple’s Virtualization framework. The first launch in our experiment used a fractional sleep unsupported by the installer’s BusyBox. We changed the wait to one second. All four reported runs share the resulting guest image.

```sh
sh prepare_inputs.sh "$GUEST"
chmod +x guest-init.sh
clang -fobjc-arc -fblocks -framework Foundation -framework Virtualization guest.m -o boot-guest
codesign --force --sign - --entitlements guest-entitlements.plist boot-guest
python3 -B pack_guest.py "$GUEST" "$MATCHED_PROOF"
./boot-guest "$GUEST/kernel" "$GUEST/experiment.cpio.gz" > console.log 2> launch.log
```

results.json records the measured contrasts and the contemporaneous Iowa counters. Linux reports host and process figures in kibibytes. The host's AnonHugePages is a system-wide counter. THP_enabled in process status reports eligibility. HugetlbPages covers separately allocated HugeTLB pages. The VM's global THP selection and the checker's own anonymous huge-page count at the Iowa cutoff are unknown.

Sources: [Linux huge-page controls](https://www.kernel.org/doc/html/latest/admin-guide/mm/transhuge.html), [Debian installer images](https://deb.debian.org/debian/dists/trixie/main/installer-arm64/20250803+deb13u8/images/), [Debian GNU time package](https://deb.debian.org/debian/pool/main/t/time/time_1.9-0.2_arm64.deb), [Lean release](https://github.com/leanprover/lean4/releases/tag/v4.36.0), [Sutherland’s verification record](https://math.mit.edu/~drew/grh/).
