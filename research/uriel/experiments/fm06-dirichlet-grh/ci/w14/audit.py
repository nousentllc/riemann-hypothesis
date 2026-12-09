#!/usr/bin/env python3
"""Audit the exact W14 root inventory and bind the source to the Git commit."""
import hashlib,json,re,sys
from pathlib import Path

NAMES = ["factorizationCertificate","scalarKernelFromSurj","tamePrimePowerCoordinate","wildPrimePowerCoordinate","inactivePrimePower","primePowerDvd","unitsCRTProjection","coordinateProduct","coordinateProductProjection","coordinateProductSurjective","coordinateProductKernel","inactiveFactorKernel","fullRankCertificateSound","deficientRankCertificateSound","eligibleUnitReduction","oddCostNoWitnessFromRank","boundedGenerationFromRankChecks","squarePrimes","largeSimplePrimes","largeSimpleGcd","shapeFilter","oddOrderCandidates","oddCandidatePassesShape","oddCandidateDividesGcd","oddCandidateOrderListed","checkInterval","checkIntervalSound","checkAdjacentIntervals","boundedGenerationFromListedChecks","certificateModPow","certificateModPowCast","rootFromResidue","localCoordinateFromArithmetic","certificateMatrix","fullCertificateCheck","fullCertificateCheckSound","checkedOddCandidate","boundedGenerationFromExecutableCertificates","activeFactorSet","factorActiveEquiv","certificateMatrixProductEntry"]
ALLOW={"propext","Classical.choice","Quot.sound"}
def need(ok,msg):
    if not ok:
        raise ValueError(msg)
def blob(b):
    return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def parse(s):
    need(not re.search(r"\bsorryAx\b|declaration uses ['\"]sorry['\"]",s),"sorry")
    roots={}
    for name,ax in re.findall(r"'(FM06\.Interpretation\.[^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",s):
        deps={a.strip() for a in ax.split(",") if a.strip()}
        need(name not in roots and deps<=ALLOW, "duplicate/forbidden axioms "+name)
        roots[name]=sorted(deps)
    need(set(roots)=={"FM06.Interpretation."+n for n in NAMES},"root mismatch")
    return roots
def main():
    p=Path(sys.argv[1])
    commit,source_blob,audit_blob=sys.argv[2:5]
    need(bool(re.fullmatch(r"[0-9a-f]{40}",commit)),"commit")
    source=(p/"Interpretation.lean").read_bytes()
    audit=Path(__file__).read_bytes()
    need(blob(source)==source_blob and blob(audit)==audit_blob,"blob mismatch")
    good="\n".join("'FM06.Interpretation."+n+"' depends on axioms: [propext, Classical.choice, Quot.sound]" for n in NAMES)
    parse(good)
    for bad in [good.replace("propext","sorryAx",1),good.replace("propext","Lean.ofReduceBool",1),good.split("\n",1)[1],good+"\n"+good.split("\n")[0]]:
        try:
            parse(bad)
        except ValueError:
            pass
        else:
            raise ValueError("negative control accepted")
    roots=parse((p/"kernel.log").read_text())
    verdict={"commit":commit,"w07_proof_commit":"448121ad0e29a5a77983471d1b3dc7456d7f6ae0","w06_checkpoint":"107a1194d4f48458a66340935fb889d03b13ab09","toolchain":"leanprover/lean4:v4.35.0","mathlib":"56a005855ea17e0b0958f73ec801ae140b0a1679","source_git_blob_sha":source_blob,"source_sha256":hashlib.sha256(source).hexdigest(),"audit_git_blob_sha":audit_blob,"audit_sha256":hashlib.sha256(audit).hexdigest(),"kernel_checked_targets":len(roots),"axioms":roots,"scope":"Factorization, finite CRT, rank witness, exact candidate-order list completeness and checked adjacent interval composition; typed concrete checker soundness and odd-branch composition; encoded parser, quadratic exclusion and exhaustive 100B computation remain open."}
    (p/"verdict.json").write_text(json.dumps(verdict,indent=2)+"\n")
    print(json.dumps(verdict,indent=2))
if __name__=="__main__":
    main()
