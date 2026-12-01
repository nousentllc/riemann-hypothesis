"""Regenerate every generated chunk proof source in a clean scratch directory; compare exact bytes."""
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def main():
    root=Path(__file__).resolve().parent
    files=['generate_chunk.py','generate_families.py','generate_budgets.py','select_block.py','render.py','audit_envelope.py','chunk-scan.log']
    with tempfile.TemporaryDirectory() as tmp:
        dst=Path(tmp)
        for n in files:shutil.copy2(root/n,dst/n)
        for script in files[:3]:subprocess.run([sys.executable,script],cwd=dst,check=True)
        digests={}
        for path in sorted(dst.glob('*.lean')):
            b=path.read_bytes()
            assert b==(root/path.name).read_bytes(),path.name
            digests[path.name]=hashlib.sha256(b).hexdigest()
        required={f'Ces{x}.lean' for x in range(649,701)}|{f'BudgetBatch{i}.lean' for i in range(6)}
        required|={x+'.lean' for x in ['FastPrimeTable','EndpointBits','AllFamilies','ChunkProgress','WeightData','RemainderBits','FullChunk']}
        assert set(digests)==required,set(digests)^required
        assert (dst/'chunk-plan.json').read_bytes()==(root/'chunk-plan.json').read_bytes()
        print(json.dumps(dict(generated_sources=len(digests),all_byte_identical=True,sha256=digests),indent=2))


if __name__=='__main__':main()
