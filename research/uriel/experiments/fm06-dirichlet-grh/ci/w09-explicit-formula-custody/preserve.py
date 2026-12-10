#!/usr/bin/env python3
"""Preserve exact explicit-formula and GRH artifacts, including retained failed attempts."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import zipfile

REPO = 'nousentllc/riemann-hypothesis'
PART_BYTES = 64 * 1024 * 1024
SOURCES = [('grh-instrumented-attempt1', 48644212377, 16454296966, 53082757, '22268614f42ba1616126d4a658f608de0312e632c9243182be76d9b46bca2de8', '22ba74e38a93b66b360badf50c82c42b07d55faa'), ('grh-instrumented-accepted', 48646161154, 16457717195, 53545524, 'b8fb0bb2221b7c44f618266d72df085d151228edb2c81e49e5bb004b1d56da38', '56fb030e970f21fd4ba0858411f5734726104d45'), ('negative-family-attempt1', 48644212694, 16455996667, 385320, 'a931c56afb3e7066640d21e7d3868701f7757624bd7cefcd810ccd6a4ebe06b5', '22ba74e38a93b66b360badf50c82c42b07d55faa'), ('negative-family-attempt2', 48646161151, 16456377300, 386634, 'bec3502872ef14a57b1e4338b2a28d4fff4f884ff74598cedc18269bc015d030', '56fb030e970f21fd4ba0858411f5734726104d45'), ('negative-family-core-accepted', 48649456569, 16457242760, 788207, 'dfeff326ec4d08f834ff580a30a8b8846afaa081e999d90880c8f09fa0548df6', '2b513144fd62eaa8014e0e525b971b55922c0caa'), ('negative-formula-expanded-accepted', 48651132405, 16459151346, 2055279, '62daecb8105226baa086aecb99e4210492f68537104622266b605f09dd1a2c9c', 'a3ace2f50ba430066ed5b2bd4b496c9091eb10ea')]
SELECTED = {'grh-instrumented-attempt1': ['resource-controls-live.log', 'resource-controls/LIVE-CONTROLS.json', 'resource-controls/oom/last-snapshot.json', 'resource-controls/oom/service-journal-before-cleanup.log', 'resource-controls/oom/service-cleanup.json', 'cleanup-receipt.json', 'verdict.json'], 'grh-instrumented-accepted': ['resource-controls/LIVE-CONTROLS.json', 'bridge-verdict.json', 'accepted/production-match.json', 'telemetry/process-verdict.json', 'telemetry/last-snapshot.json', 'telemetry/service-journal.log', 'telemetry/service-cleanup.json', 'kernel.log', 'W14WaveBGRHGlobal-resource.log', 'verdict.json', 'cleanup-receipt.json', 'W14WaveBGRHGlobal.lean', 'W14WaveBGRHGlobal.olean'], 'negative-family-attempt1': ['compile-summary.json', 'W09ContinuationAudit.log', 'W09ContinuationAudit-resource.log', 'verdict.json', 'audit-controls.json', 'audit-controls-optimized.json', 'environment-identity.json', 'protocol.json', 'W09NegativeShiftFamilies.log', 'W09NegativeShiftFamilies-resource.log', 'W09RealPerron.log', 'W09RealPerron-resource.log', 'W09NegativeShiftIdentity.log', 'W09NegativeShiftIdentity-resource.log', 'W09NegativeShiftEstimates.log', 'W09NegativeShiftEstimates-resource.log', 'W09NormalizedNegativeShift.log', 'W09NormalizedNegativeShift-resource.log'], 'negative-family-attempt2': ['compile-summary.json', 'W09ContinuationAudit.log', 'W09ContinuationAudit-resource.log', 'verdict.json', 'audit-controls.json', 'audit-controls-optimized.json', 'environment-identity.json', 'protocol.json', 'W09NegativeShiftFamilies.log', 'W09NegativeShiftFamilies-resource.log', 'W09RealPerron.log', 'W09RealPerron-resource.log', 'W09NegativeShiftIdentity.log', 'W09NegativeShiftIdentity-resource.log', 'W09NegativeShiftEstimates.log', 'W09NegativeShiftEstimates-resource.log', 'W09NormalizedNegativeShift.log', 'W09NormalizedNegativeShift-resource.log'], 'negative-family-core-accepted': ['compile-summary.json', 'W09ContinuationAudit.log', 'W09ContinuationAudit-resource.log', 'verdict.json', 'audit-controls.json', 'audit-controls-optimized.json', 'environment-identity.json', 'protocol.json', 'W09NegativeShiftFamilies.log', 'W09NegativeShiftFamilies-resource.log', 'W09RealPerron.log', 'W09RealPerron-resource.log', 'W09NegativeShiftIdentity.log', 'W09NegativeShiftIdentity-resource.log', 'W09NegativeShiftEstimates.log', 'W09NegativeShiftEstimates-resource.log', 'W09NormalizedNegativeShift.log', 'W09NormalizedNegativeShift-resource.log'], 'negative-formula-expanded-accepted': ['compile-summary.json', 'W09ContinuationAudit.log', 'W09ContinuationAudit-resource.log', 'verdict.json', 'audit-controls.json', 'audit-controls-optimized.json', 'environment-identity.json', 'protocol.json', 'targets.txt', 'W09NegativeShiftEstimates.log', 'W09NegativeShiftEstimates-resource.log', 'W09RealPerron.log', 'W09RealPerron-resource.log', 'W09NegativeShiftFamilies.log', 'W09NegativeShiftFamilies-resource.log', 'W09NegativeShiftIdentity.log', 'W09NegativeShiftIdentity-resource.log', 'W09NormalizedNegativeShift.log', 'W09NormalizedNegativeShift-resource.log', 'W09NegativeGammaDerivative.log', 'W09NegativeGammaDerivative-resource.log', 'W09NegativeGammaSeries.log', 'W09NegativeGammaSeries-resource.log', 'W09NegativeLogDerivative.log', 'W09NegativeLogDerivative-resource.log', 'W09NegativeZeroDerivative.log', 'W09NegativeZeroDerivative-resource.log', 'W09NegativeDerivativeAssembly.log', 'W09NegativeDerivativeAssembly-resource.log', 'W09NegativeUnpairedIdentity.log', 'W09NegativeUnpairedIdentity-resource.log', 'W09NormalizedUnpairedIdentity.log', 'W09NormalizedUnpairedIdentity-resource.log']}

def require(ok, message):
    if not ok:
        raise ValueError(message)

def digest(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()

def main():
    out, temp = map(Path, sys.argv[1:3])
    require(os.environ['GITHUB_REPOSITORY'] == REPO, 'repository mismatch')
    out.mkdir(parents=True, exist_ok=True)
    temp.mkdir(parents=True, exist_ok=True)
    records = []
    for label, run, artifact, size, expected, head in SOURCES:
        meta = json.loads(subprocess.check_output(['gh', 'api', f'repos/{REPO}/actions/artifacts/{artifact}']))
        require(meta['id'] == artifact and meta['size_in_bytes'] == size
                and meta['digest'] == 'sha256:' + expected and not meta['expired']
                and meta['workflow_run']['id'] == run and meta['workflow_run']['head_sha'] == head,
                'artifact identity mismatch ' + label)
        archive = temp / f'{artifact}.zip'
        headers = f"Authorization: Bearer {os.environ['GH_TOKEN']}\nAccept: application/vnd.github+json\n"
        subprocess.run(['curl', '--retry', '3', '--fail', '--silent', '--show-error', '--location',
                        '--header', '@-', '--output', str(archive),
                        f'https://api.github.com/repos/{REPO}/actions/artifacts/{artifact}/zip'],
                       input=headers.encode(), check=True)
        require(archive.stat().st_size == size and digest(archive) == expected, 'ZIP identity ' + label)
        dest = out / label
        dest.mkdir(parents=True, exist_ok=True)
        parts = []
        with archive.open('rb') as f:
            index = 0
            while data := f.read(PART_BYTES):
                index += 1
                name = f'artifact-{artifact}.zip' if size <= PART_BYTES else f'artifact-{artifact}.zip.part{index:03d}'
                target = dest / name
                require(not target.exists() or target.read_bytes() == data, 'existing preserved bytes differ')
                target.write_bytes(data)
                parts.append({'path': name, 'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest()})
        with zipfile.ZipFile(archive) as z:
            require(len(z.namelist()) == len(set(z.namelist())) and z.testzip() is None, 'ZIP CRC or duplicate')
            selected = []
            for name in SELECTED[label]:
                if name not in z.namelist():
                    # An absent cancellation receipt is evidence, not a reason
                    # to invent or silently replace that receipt.
                    selected.append({'archive_member': name, 'status': 'ABSENT'})
                    continue
                data = z.read(name)
                target = dest / 'selected' / name
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(data)
                selected.append({'archive_member': name, 'status': 'COPIED',
                                 'sha256': hashlib.sha256(data).hexdigest(), 'bytes': len(data)})
        record = {'label': label, 'source_run': run, 'source_head': head,
                  'artifact_id': artifact, 'zip_bytes': size, 'zip_sha256': expected,
                  'zip_crc': 'PASS', 'parts': parts, 'selected_receipts': selected,
                  'scope': 'Exact artifact custody only; scientific acceptance is stated in the study report.'}
        (dest / 'ARCHIVE.json').write_text(json.dumps(record, indent=2) + '\n')
        records.append(record)
        archive.unlink()
        print(json.dumps({'label': label, 'artifact_id': artifact, 'bytes': size, 'parts': len(parts), 'status': 'PRESERVED'}), flush=True)
    (out / 'CUSTODY.json').write_text(json.dumps({'repository': REPO, 'archives': records}, indent=2) + '\n')
    lines = []
    for p in sorted(out.rglob('*')):
        if p.is_file() and p.name != 'CUSTODY-SHA256SUMS':
            lines.append(digest(p) + '  ' + str(p.relative_to(out)))
    (out / 'CUSTODY-SHA256SUMS').write_text('\n'.join(lines) + '\n')

if __name__ == '__main__':
    main()
