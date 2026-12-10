# Wave B cleanup controls

The full100 proof stage in run `48514539474` passed; its final cleanup step
failed because the import mount was busy. This helper treats cleanup as its
own operational result and retains proof acceptance independently.

Run the helper from outside the import filesystem, after saving proof and
resource receipts:

```bash
sudo python3 cleanup_resources.py --resource-root "$RUNNER_TEMP" \
  --receipt "$OUT/cleanup.json"
```

The helper only addresses `w14d10-imports`, its expected loop backing image
`w14d10-imports.btrfs`, and `wave-b.swap` under the specified resource root.
It verifies identity, syncs the filesystem, retries ordinary unmount within
a bounded budget, and records diagnostics. A busy mount or retained loop
association preserves the image. Swap deletion requires a successful
deactivation and a second inactive-state check. It never signals mount
holders, forces an unmount, or uses a lazy unmount. A final failure remains
a nonzero result; it is not relabeled as a successful cleanup.

The ten failure-injection unit controls run under normal and optimized
Python. Three hosted Linux tests exercise ordinary unmount, an actual busy
working-directory holder, and active swap with an injected deactivation
failure. Only the test harness may terminate a process that it created.
The Linux mount fixture is a 32 MiB ext4 loop filesystem; it tests the shared
VFS/loop failure boundary, not btrfs compression. The swap fixture is 16 MiB.
No skipped live test counts as a pass.

The dedicated five-minute workflow retains source bytes, test logs,
individual command receipts, and hashes. Its paths do not trigger the old
full100 recovery workflow. Updating the original workflow is a subsequent
integration step after these controls are accepted.
