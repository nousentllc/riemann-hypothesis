"""Guard root identity and axiom boundaries before an expensive full application replay."""
from contextlib import chdir
import hashlib
import json
from pathlib import Path
import sys
import tempfile
import unittest

HERE=Path(__file__).resolve().parent
KIT=HERE if (HERE/'inputs.json').is_file() else HERE.parents[1]/'dedicated-cloud'
sys.path.insert(0,str(KIT))
with chdir(KIT):
    import replay_applications as app

class TestEvidence(unittest.TestCase):
    def test_readback(self):
        targets={**app.ORIGINAL,**app.REFINED}
        lines=[]
        for name,t in targets.items():
            ax=app.STD | (app.NATIVE if name in app.ORIGINAL else set())
            lines.extend([f'{name} : {t}',f"'{name}' depends on axioms: [{', '.join(sorted(ax))}]"])
        log='\n'.join(lines)
        self.assertEqual(len(app.accepted_readback(log,targets)),4)
        for altered in (log.replace('Classical.choice','ExternalAxiom',1),
                        log.replace('bach2_unconditional : ','bach2_unconditional (h : False) : ',1),
                        log.replace('FM06.ProviderReplay.miller :','Other :',1)):
            with self.assertRaises(ValueError):
                app.accepted_readback(altered,targets)

    def test_serialized_identity(self):
        with tempfile.TemporaryDirectory() as d:
            target=Path(d)/'stream'
            def stream(kind='thm'):
                rows=[{'in':1,'str':{'pre':0,'str':'Root'}},{'in':2,'str':{'pre':0,'str':'P'}},
                      {'axiom':{'name':2,'type':0,'isUnsafe':False}},
                      {kind:{'name':1,'type':2,'value':3,'isUnsafe':False}}]
                target.write_bytes(b''.join((json.dumps(r,separators=(',',':'))+'\n').encode() for r in rows))
            stream()
            self.assertEqual(app.audit(target,{'Root'},{'P'})['sha256'],hashlib.sha256(target.read_bytes()).hexdigest())
            for roots,allowed in (({'Root'},set()),({'Missing'},{'P'})):
                with self.assertRaises(ValueError): app.audit(target,roots,allowed)
            stream('axiom')
            with self.assertRaises(ValueError): app.audit(target,{'Root'},{'P'})

if __name__=='__main__':
    unittest.main()
