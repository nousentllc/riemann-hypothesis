# From Enumeration to Certification

**v0.3.1 author review copy, 10 December 2026.** The proposed correction to the wheel lemma requires the author's explicit acceptance. For an exact counterexample and the checks of production code, read [the referee register](referee/issue-register.md). The 100-batch theorem quantifies over primitive characters of odd prime order. The accepted finite result supplies a sufficient cutoff through ten million, with strictness above three. Exact certified records reach 63. The 24 records through one hundred billion come from the numerical campaign.

## Build and check

Unpack the source-and-evidence ZIP, change to its top-level directory, and run the commands below. Python 3.11+ and a TeX installation with pdfLaTeX, Latin Modern and the packages in source/preamble.tex are required. The build checks the engine and 158 installed input hashes in tex-lock.json, including the format and font map. An installation with different hashes can render a comparison copy with --allow-different-tex. Verification-v031 records the exact reference build and its warnings. The system TeX distribution and binaries are external dependencies.

```sh
sha256sum -c SHA256SUMS
python3 build.py --output /tmp/fm06-w14-build
python3 checks/check_w14_revision.py --out /tmp/fm06-w14-original-validation.json
```

The main editable file is source/w14.tex. Original arithmetic code and evidence are in checks/ and evidence/. Use the commands in [referee/README.md](referee/README.md) with W14 set to the extracted supplement directory. The forensic check and the links to both exact public receipt copies are in [formal/W14-FORMAL-AUDIT.md](formal/W14-FORMAL-AUDIT.md). The 744,955-byte receipt is permanently retrievable at the frozen Git revision. Full producer closure restoration uses 100 upstream artifacts and a separate G3 input. Public access to a durable full copy remains unverified. The historical scientific/resource steps succeeded, the unmount failed and the artifact upload then succeeded. The million-domain cancellation and later bounded timeout were separate runs.

This candidate incorporates original research, attributed sources and historical readbacks under their applicable terms. Rights and license for a new public deposit await author confirmation. The cited external papers are available from their publishers or authors. The SHA-256 manifest covers the editable and evidentiary payload. The accompanying release manifest identifies the separately supplied PDF.
