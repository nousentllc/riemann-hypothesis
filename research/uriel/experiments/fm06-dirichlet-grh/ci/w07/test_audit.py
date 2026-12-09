#!/usr/bin/env python3
"""Synthetic negative controls for the log parser, not a Lean proof check."""
import unittest
from audit import audit_log, git_blob_sha, NAMES, PREFIX

class AuditTests(unittest.TestCase):
    def setUp(self):
        self.lines = [f"'{PREFIX}{n}' depends on axioms: [propext, Classical.choice, Quot.sound]" for n in NAMES]

    def test_complete(self):
        self.assertEqual(len(audit_log('\n'.join(self.lines))), len(NAMES))

    def test_axiom_free(self):
        self.lines[0] = f"'{PREFIX}{NAMES[0]}' does not depend on any axioms"
        self.assertEqual(audit_log('\n'.join(self.lines))[PREFIX + NAMES[0]], [])

    def test_missing(self):
        with self.assertRaises(ValueError):
            audit_log('\n'.join(self.lines[:-1]))

    def test_duplicate(self):
        with self.assertRaises(ValueError):
            audit_log('\n'.join(self.lines + self.lines[:1]))

    def test_unlisted_declaration(self):
        with self.assertRaises(ValueError):
            audit_log('\n'.join(self.lines + [f"'{PREFIX}unlisted' does not depend on any axioms"]))

    def test_forbidden_axiom(self):
        for ax in ['sorryAx', 'FM06.unprovedPremise']:
            with self.subTest(ax=ax), self.assertRaises(ValueError):
                audit_log('\n'.join(self.lines).replace('propext', ax, 1))

    def test_sorry_warning(self):
        with self.assertRaises(ValueError):
            audit_log('\n'.join(self.lines) + "\nwarning: declaration uses 'sorry'")

    def test_git_blob(self):
        self.assertEqual(git_blob_sha(b''), 'e69de29bb2d1d6434b8b29ae775ad8c2e48c5391')

if __name__ == '__main__':
    unittest.main()
