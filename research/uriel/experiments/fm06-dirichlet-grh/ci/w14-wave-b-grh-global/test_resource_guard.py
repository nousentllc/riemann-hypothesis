#!/usr/bin/env python3
"""Local fail-closed controls; live cgroup controls are separate."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time
import unittest
from unittest.mock import patch
import resource_guard as guard


class Controls(unittest.TestCase):
    def setUp(self):
        self.spec = {'unit': 'fm06-grh-control.service', 'memory_high': 48 * 1024**2,
                     'memory_max': 64 * 1024**2, 'swap_max': 0, 'tasks_max': 16,
                     'cpu_percent': 100, 'uid': os.getuid(), 'gid': os.getgid()}
        self.props = {'Id': self.spec['unit'], 'OOMPolicy': 'kill', 'KillMode': 'control-group',
                      'User': str(os.getuid()), 'Group': str(os.getgid())}
        self.values = {'memory.high': str(self.spec['memory_high']), 'memory.max': str(self.spec['memory_max']),
                       'memory.swap.max': '0', 'pids.max': '16', 'cpu.max': '100000 100000',
                       'memory.oom.group': '1'}

    def test_actual_limit_readback_required(self):
        guard.verify_limits(self.props, self.values, self.spec)
        for key in self.values:
            changed = dict(self.values)
            changed[key] = 'max' if key != 'cpu.max' else 'max 100000'
            with self.assertRaises((ValueError, KeyError)):
                guard.verify_limits(self.props, changed, self.spec)

    def test_wrong_service_or_user_is_rejected(self):
        for key, val in [('Id', 'unrelated.service'), ('User', str(os.getuid()+100)),
                         ('Group', str(os.getgid()+100)), ('OOMPolicy', 'continue'), ('KillMode', 'process')]:
            props = dict(self.props)
            props[key] = val
            with self.assertRaises(ValueError):
                guard.verify_limits(props, self.values, self.spec)

    def test_unit_scope_is_restricted(self):
        for unit in ['ssh.service', 'fm06-grh-../ssh.service', 'fm06-grh-$token.service', '--all']:
            with self.assertRaises(ValueError):
                guard.valid_unit(unit)

    def test_memory_units(self):
        self.assertEqual(guard.memory_info('MemAvailable: 123 kB\nSwapFree: 456 kB\n'),
                         {'MemAvailable': 125952, 'SwapFree': 466944})

    def test_stale_step_is_not_terminal_service(self):
        self.assertFalse(guard.terminal({'ActiveState':'active','SubState':'running'}))
        self.assertTrue(guard.terminal({'ActiveState':'active','SubState':'exited'}))
        self.assertTrue(guard.terminal({'ActiveState':'failed','SubState':'failed'}))

    def test_worker_gate_controls_actual_execution(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            spec = {'unit':'fm06-grh-test.service','token':'exact-token','environment':{},
                    'cwd':str(root),'kernel_log':str(root/'kernel.log'),
                    'command':[sys.executable,'-c','print("ACTUAL_CHILD_EXECUTED")']}
            (root/'state.json').write_text(json.dumps(spec))
            proc = subprocess.Popen([sys.executable,str(Path(__file__).with_name('guarded_worker.py')),str(root/'state.json')])
            try:
                deadline=time.monotonic()+5
                while not (root/'worker-status.json').exists() and time.monotonic()<deadline:
                    time.sleep(.02)
                self.assertFalse((root/'kernel.log').exists())
                (root/'gate.json').write_text(json.dumps({'token':'exact-token','unit':spec['unit']}))
                self.assertEqual(proc.wait(timeout=5),0)
                self.assertIn('ACTUAL_CHILD_EXECUTED',(root/'kernel.log').read_text())
                self.assertEqual(json.loads((root/'worker-status.json').read_text())['exit_code'],0)
            finally:
                if proc.poll() is None:proc.kill();proc.wait()

    def test_worker_rejects_wrong_gate_without_execution(self):
        with tempfile.TemporaryDirectory() as temp:
            root=Path(temp)
            spec={'unit':'fm06-grh-test.service','token':'correct','environment':{},'cwd':str(root),
                  'kernel_log':str(root/'kernel.log'),'command':[sys.executable,'-c','raise SystemExit(0)']}
            (root/'state.json').write_text(json.dumps(spec))
            (root/'gate.json').write_text(json.dumps({'token':'wrong','unit':spec['unit']}))
            proc=subprocess.run([sys.executable,str(Path(__file__).with_name('guarded_worker.py')),str(root/'state.json')],timeout=5)
            self.assertEqual(proc.returncode,125)
            self.assertFalse((root/'kernel.log').exists())

    def test_zero_exit_without_worker_or_limits_is_not_success(self):
        with tempfile.TemporaryDirectory() as temp:
            root=Path(temp)
            state={'unit':'fm06-grh-test.service','guard_reason':None}
            (root/'state.json').write_text(json.dumps(state))
            props={'Id':state['unit'],'ActiveState':'active','SubState':'exited','Result':'success','ExecMainStatus':'0'}
            with patch.object(guard,'snapshot',return_value={'properties':props}),patch.object(guard,'save_checkpoint'),patch.object(guard,'command',return_value=argparse.Namespace(stdout='',stderr='')):
                self.assertEqual(guard.finish(argparse.Namespace(out=root)),1)
                (root/'worker-status.json').write_text(json.dumps({'status':'COMMAND_EXITED','exit_code':0}))
                self.assertEqual(guard.finish(argparse.Namespace(out=root)),1)


if __name__=='__main__':
    unittest.main()
