"""Offline archive, identity, coverage and streaming retrieval controls."""
import copy
import hashlib
import json
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch
import zipfile

import production_sources as src
import preserve
import restore_custody as rec


class RestoreTests(unittest.TestCase):
    def setUp(self):
        self.tmp=tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.p=Path(self.tmp.name)
        self.assets={}
        self.receipts=[]
        self.manifests=[]
        self.part=hashlib.sha256(b"partition").hexdigest()
        for module in (rec,preserve):
            pa=patch.object(module,"PARTITION",self.part)
            pa.start();self.addCleanup(pa.stop)
        pa=patch.object(rec,"draft",return_value={});pa.start();self.addCleanup(pa.stop)
        pa=patch.object(rec,"get",side_effect=self.get);pa.start();self.addCleanup(pa.stop)
        for i in range(10):
            row=dict(batch=i,job_id=100+i,run_attempt=2 if i==5 else 1,run=src.RUN,source_head=src.PIN,id=1000+i)
            row["name"]=f'fm06-w14-odd-packed-10m-batch-{i}-{src.RUN}-{row["run_attempt"]}'
            path=self.p/src.asset_name(row)
            with zipfile.ZipFile(path,"w") as z:
                z.writestr("common/partition.csv",b"partition")
                z.writestr("common/packed-verdict.json",json.dumps({"status":"PASS"}))
                root=f"FM06.OddScale.B10000000Y167Batch{i:03d}.excluded"
                v=dict(status="PASS",batch=i,B=10000000,y=167,lo=3+9999998*i//100,
                       hi=2+9999998*(i+1)//100,root=root,roots={root:["Quot.sound"]},olean_sha256="f"*64)
                z.writestr("batch/verdict.json",json.dumps(v))
                for k in range(i*10,i*10+10):
                    z.writestr(f"groups/g{k:04d}/verdict.json",json.dumps(dict(status="PASS",plan={"k":k})))
                for k in range(21):
                    z.writestr(f"{k}.olean",b"proof")
            row.update(self.register(path,2000+i))
            row.update(digest="sha256:"+row["sha256"],size_in_bytes=row["bytes"])
            row.update(preserve.verify(path,i))
            m=dict(run=src.RUN,source_head=src.PIN,release_id=src.RELEASE,shard=i,
                   partition_sha256=self.part,snapshot_batches=list(range(10)),records=[row])
            self.manifests.append(m)
            self.receipts.append(dict(status="PASS",release=src.RELEASE,shard=i,archives=1,zip_bytes=row["bytes"],manifest={}))
            self.repin(i)

    def register(self,path,id):
        self.assets[id]=path
        return dict(readback="PASS",release_asset_id=id,release_name=path.name,bytes=path.stat().st_size,sha256=src.sha(path))

    def repin(self,i):
        m=self.manifests[i];p=self.p/f"m{i}.json";p.write_text(json.dumps(m))
        self.receipts[i]["manifest"]=self.register(p,3000+i)
        self.receipts[i]["archives"]=len(m["records"])
        self.receipts[i]["zip_bytes"]=sum(r["bytes"] for r in m["records"])

    def get(self,path,dest,digest,size):
        shutil.copy(self.assets[int(path.split("/")[-1])],dest)
        rec.require(dest.stat().st_size==size and src.sha(dest)==digest,"digest")

    def run_restore(self,verify=False):
        rec.restore(self.receipts,self.p/"out",verify)

    def rejects(self):
        self.assertRaises(ValueError,self.run_restore)

    def test_full_restore(self):
        self.run_restore()
        self.assertEqual(len(list((self.p/"out").glob("*.zip"))),10)
        self.assertEqual(json.loads((self.p/"out"/"RESTORE.json").read_text())["mode"],"restore")

    def test_streamed_verify(self):
        self.run_restore(True)
        self.assertEqual(len(list((self.p/"out").glob("*.zip"))),0)
        self.assertEqual(len(json.loads((self.p/"out"/"RESTORE.json").read_text())["files"]),10)

    def test_digest_mismatch(self):
        self.assets[2001].write_bytes(b"bad")
        self.rejects()

    def test_duplicate_artifact(self):
        self.manifests[1]["records"][0]["id"]=1000
        self.repin(1)
        self.rejects()

    def test_duplicate_job(self):
        self.manifests[1]["records"][0]["job_id"]=100
        self.repin(1)
        self.rejects()

    def test_missing_batch(self):
        self.manifests[1]["records"]=[]
        self.repin(1)
        self.rejects()

    def test_mixed_snapshot(self):
        self.manifests[3]["snapshot_batches"]=list(range(9))
        self.repin(3)
        self.rejects()

    def test_bad_shard(self):
        self.manifests[3]["shard"]=4
        self.repin(3)
        self.rejects()

    def test_duplicate_receipt(self):
        self.receipts[9]=self.receipts[8]
        self.rejects()

    def test_wrong_attempt(self):
        self.manifests[5]["records"][0]["run_attempt"]=1
        self.repin(5)
        self.rejects()

    def test_wrong_source(self):
        self.manifests[3]["source_head"]="a"*40
        self.repin(3)
        self.rejects()

    def test_manifest_digest(self):
        self.receipts[0]["manifest"]["sha256"]="b"*64
        self.rejects()


if __name__ == "__main__":
    unittest.main()
