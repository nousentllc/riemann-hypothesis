#!/usr/bin/env python3
"""Fail-closed audit of named W07 kernel targets and Git source identity."""
import hashlib
import json
import re
import sys
from pathlib import Path

NAMES = ["unitValuePowOne","reductionKernelCard","factorsThroughOfCoprimeKernel","primitiveProperReduction","primitivePrimeStep","factorsThroughOfPowerKernel","wildPowerKernel","primitiveWildExclusion","primitivePrimeDivisorShape","exactOddPrimeConductorNecessary","changeLevelTorsionIff","primitiveTorsionFiberEquiv","primitiveTorsionFiberCard","torsionCountCyclicUnits","oddPrimePowerTorsionCount","powerTorsionEquiv","torsionCountMulCoprime","torsionCountCoprimeTotient","twoPowerOddTorsionCount","torsionCountDivisorSum","torsionArithmetic","primitiveArithmetic","torsionArithmeticApply","primitiveArithmeticApply","torsionArithmeticMultiplicative","torsionArithmeticConvolution","primitiveArithmeticMobius","primitiveArithmeticMultiplicative","primitivePrimePowerDifference","primePowerTorsionSucc","primitivePrimePowerClosed","primitiveArithmeticClosedProduct","exactPrimeTorsionEquiv","exactOddPrimeCountProduct","exactOddPrimeCountClosed","exactPrimeCountAtOne","ExactPrimitive","PrimitiveLines","primitiveLineMap","conductorEqOfZpowersEq","primeGeneratorOfMem","primitiveLineFiberCard","primitiveLineCardinality"]
PREFIX = 'FM06.Conductor.'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}

def require(condition, message):
    if not condition:
        raise ValueError(message)

def git_blob_sha(data):
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\x00' + data).hexdigest()

def audit_log(log):
    require(not re.search(r"\bsorryAx\b|declaration uses ['\"]sorry['\"]", log),
            "sorry dependency or warning detected")
    pattern = r"'(FM06\.Conductor\.[^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
    roots = {}
    for name, axioms in re.findall(pattern, log):
        require(name not in roots, f"duplicate audit entry: {name}")
        deps = {x.strip() for x in axioms.split(',') if x.strip()}
        require(deps <= ALLOWED, f"unexpected axioms in {name}: {deps - ALLOWED}")
        roots[name] = sorted(deps)
    require(set(roots) == {PREFIX + n for n in NAMES},
            f"audit target mismatch: {sorted(roots)}")
    return roots

def main():
    p = Path(sys.argv[1])
    commit, expected_source_blob, expected_audit_blob = sys.argv[2:5]
    require(bool(re.fullmatch(r'[0-9a-f]{40}', commit)), "invalid commit")
    source = (p / 'ConductorReduction.lean').read_bytes()
    audit = Path(__file__).read_bytes()
    require(git_blob_sha(source) == expected_source_blob, "source blob mismatch")
    require(git_blob_sha(audit) == expected_audit_blob, "audit blob mismatch")
    roots = audit_log((p / 'kernel.log').read_text())
    verdict = {
        'scope': 'W07 necessity, conductor fibers, CRT, Mobius inversion, global exact prime-order count and line cardinality; independent replay remains open',
        'verification_kind': 'stock Lean source kernel check; not independent export replay',
        'commit': commit,
        'toolchain': 'leanprover/lean4:v4.35.0',
        'mathlib': '56a005855ea17e0b0958f73ec801ae140b0a1679',
        'source_git_blob_sha': expected_source_blob,
        'source_sha256': hashlib.sha256(source).hexdigest(),
        'audit_git_blob_sha': expected_audit_blob,
        'audit_sha256': hashlib.sha256(audit).hexdigest(),
        'kernel_checked_targets': len(roots),
        'axioms': roots,
    }
    (p / 'verdict.json').write_text(json.dumps(verdict, indent=2) + '\n')
    print(json.dumps(verdict, indent=2))

if __name__ == '__main__':
    main()
