# Bounded cleanup repair and test protocol

## Failure being repaired

Full100 run [48514539474](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48514539474), source `0fe9efe233b55ebd4b80b565fd34074abd56cda9`, accepted the complete finite proof and uploaded the evidence artifact. The final cleanup failed with `umount: .../w14d10-imports: target is busy` (exit 32). The original shell step stopped immediately, so it did not reach its independent swap cleanup. The holder was not logged. This repair adds bounded retries, diagnostic evidence, independent swap cleanup, and backing-file guards. It cannot promise that a persistent holder will disappear.

## Exact use

Save scientific/resource receipts before cleanup. Run from a disposable Linux runner with `sudo`, using the resource root that created the fixed study paths:

```bash
sudo python3 cleanup_resources.py \
  --resource-root "$RUNNER_TEMP" \
  --receipt "$RUNNER_TEMP/w14-odd-scale/result/cleanup.json"
```

The helper touches only `w14d10-imports`, `w14d10-imports.btrfs`, and `wave-b.swap` directly below that root. It verifies that the import mount uses the expected image's loop device. It uses three ordinary unmount attempts by default, one-second retry delays, and a 15-second limit for each command. It does not force or lazily detach a mount, kill mount holders, detach unrelated loop devices, or disable other swap areas. If an unmount or loop-detachment check fails, the image remains. If `swapoff` or the inactive-state check fails, the swap file remains. Import cleanup failure does not suppress the independent swap attempt. The final exit status remains nonzero on failure, and `cleanup.json` records command results and preservation decisions.

The script rejects symlink resources and a receipt path inside the import mount. It is designed for the study's trusted, ephemeral runner, not concurrent management of an adversarial mount namespace. Do not create or remount these resources concurrently with cleanup.

## Validation

Run the bounded policy suite without privileges:

```bash
python3 -m unittest -v test_cleanup
```

The **10 policy tests passed locally** on December 10, 2026. They cover normal cleanup, a transient busy response, persistent EBUSY, an unexpected mount source, a remaining loop association, swapoff failure, a reported swapoff success with swap still active, an image symlink, a query failure, and idempotence.

Run the real Linux tests in a separate five-minute `ubuntu-24.04` job:

```bash
sudo python3 test_cleanup_linux.py
```

Required commands are Python 3, `mount`, `umount`, `findmnt`, `losetup`, `swapon`, `swapoff`, `sync`, `fuser`, `mkfs.ext4`, `mkswap`, and `dd`. Ubuntu packages are `util-linux`, `e2fsprogs`, and `psmisc`. Missing root capabilities or missing commands fail the integration entry point; they do not count as passed or silently skipped tests.

The **three intended real-kernel tests** are (1) normal loop unmount, (2) a busy cwd holder that stays alive and preserves the image until the harness releases its own child, and (3) a real active 16 MiB swap area with injected `swapoff` failure that must preserve the file, followed by actual cleanup. Each mount fixture is only 32 MiB. The integration harness uses **ext4** to test Linux VFS busy-mount and loop-detachment behavior. Production uses **Btrfs with compression**. These tests do not validate Btrfs-specific allocation, compression, or performance; production cleanup receipts must still record the actual result. Real integration tests could not execute in the local runtime because it has neither root mount capabilities nor sudo.

## Workflow adoption

Hosted run [48527344449](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48527344449), source `059f39f2d1258b0ef053e53a791576855f09a954`, passed the ten policy tests and three Linux guard tests. Receipt review nevertheless found a diagnostic gap: `fuser -vm -- <mount>` failed to list the holder. The current candidate removes `--` for the validated absolute path and strengthens the busy-holder test to require diagnostic exit zero and the holder's PID in the output. The original hosted receipt must be retained; acceptance of the strengthened diagnostic check requires its own hosted run. This correction does not negate the previously observed backing-file/swap preservation behavior.

`full100-cleanup.patch` is a proposed patch against the original workflow, not an applied change. That workflow has a push trigger on its own path: applying the patch on the research branch launches the expensive full100 job. First commit/run only the standalone helper and the separate cleanup-test workflow. Reuse this helper in an authorized continuation job after the hosted tests pass. Keep artifact upload under `if: always()` so a cleanup failure remains visible without losing scientific receipts.
