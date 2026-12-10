#!/usr/bin/env python3
"""Select the exact unarchived complement after successful 100-batch production."""
import hashlib
import json
import os
from pathlib import Path
import sys

from production_sources import inventory, require

REMAINING = [79, 83, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99]
PRIOR_SHA256 = "fa917649b4679e661f29d08fbaeee3468896652a39e7734b654270722d5dc314"


def remaining(prior, current):
    require(set(current) == set(range(100)), "complete production inventory required")
    keys = [x["batch"] for x in prior]
    require(len(keys) == 86 and len(set(keys)) == 86 and keys == sorted(keys), "prior scope")
    require(set(keys).isdisjoint(REMAINING) and set(keys) | set(REMAINING) == set(range(100)),
            "unexpected complement")
    for row in prior:
        require(row == current[row["batch"]], "prior source identity changed")
    return [current[i] for i in REMAINING]


def tests():
    import copy
    import unittest

    class ComplementTests(unittest.TestCase):
        def setUp(self):
            self.all = {i:dict(batch=i,job_id=1000+i,run_attempt=1,id=2000+i,
                               digest="sha256:"+str(i).zfill(64)) for i in range(100)}
            self.old = [copy.deepcopy(self.all[i]) for i in range(100) if i not in REMAINING]

        def test_exact_scope(self):
            self.assertEqual([r["batch"] for r in remaining(self.old,self.all)],REMAINING)

        def test_incomplete_current(self):
            del self.all[99]
            self.assertRaises(ValueError,remaining,self.old,self.all)

        def test_repeated_prior(self):
            self.old[1]=self.old[0]
            self.assertRaises(ValueError,remaining,self.old,self.all)

        def test_moved_attempt(self):
            self.all[0]["run_attempt"]=2
            self.assertRaises(ValueError,remaining,self.old,self.all)

        def test_changed_archive(self):
            self.all[0]["digest"]="sha256:"+"f"*64
            self.assertRaises(ValueError,remaining,self.old,self.all)

        def test_wrong_complement(self):
            self.old.pop()
            self.old.append(copy.deepcopy(self.all[99]))
            self.assertRaises(ValueError,remaining,self.old,self.all)

    result=unittest.TextTestRunner(verbosity=2).run(unittest.defaultTestLoader.loadTestsFromTestCase(ComplementTests))
    require(result.wasSuccessful(),"complement controls failed")


def main():
    if sys.argv[1:]==["--test"]:
        tests()
        return
    require(len(sys.argv)==2,"supply the prior source snapshot")
    raw=Path(sys.argv[1]).read_bytes()
    require(hashlib.sha256(raw).hexdigest()==PRIOR_SHA256,"prior source snapshot digest")
    selected=remaining(json.loads(raw),inventory(100))
    payload=json.dumps(selected,separators=(",",":"))
    with open(os.environ["GITHUB_OUTPUT"],"a") as f:
        print("selected="+payload,file=f)
    print("Final custody snapshot",len(selected),"batches",REMAINING)
    print("SOURCE_SNAPSHOT",payload)


if __name__=="__main__":
    main()
