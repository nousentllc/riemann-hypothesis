# FM-06 · W09 · A Candidate Sharp Conditional Bound for Prime Generation of Multiplicative Groups

Working revision v0.2.1, 10 December 2026. Justin Candler, Nous Enterprises LLC. Author review pending.

Read the full manuscript in pdf/FM06_W09_Sharp_Bound_v0.2.1.pdf. The editable entry point is source/w09.tex. ERRATUM.tex contains the core phase-domain replacement. CLAIM-LEDGER.md records the claim boundaries. This packet is self-contained for the included numerical checks and manuscript build. The original large computations and proof exports are separate historical dependencies.

## Scope

This revision corrects the distinction between the supremum over all phases and the maximum over quadratic phases. The unrestricted paired bound suffices for both parities on the original twelve cells. The refinement bounds the actual contribution from an odd character of prime order. Two explicit test cases distinguish the phase domains. Their direct evaluation uses geometric sums and finite smoothing. The original status cutoff is 9 December 2026, with a 10 December correction and test report. The new analytic-frontier investigation lies outside this revision.

## Reproduction

The checks were run with Python 3.12, python-flint 0.9.0, mpmath 1.3.0 and GNU g++ 14.2 under Linux. Building the PDF requires a configured pdfLaTeX with the packages listed in source/preamble.tex, including Latin Modern, amsmath, amsthm, microtype, booktabs, xurl and hyperref. Build and verification scripts run from the package root. The first command verifies the exact delivered bytes before a local rebuild.

```sh
sha256sum -c SHA256SUMS
python3 -m pip install -r requirements.txt
sh verify.sh
sh build.sh
```

The build uses three passes and checks the log for unresolved references and overfull boxes. Executable examples require Python assertions. The check script leaves the stored numerical verdicts unchanged. A new PDF can differ at the byte level across TeX installations. The source, input and output inventories separate textual corrections from numerical claims.

## Provenance

The base is FM06_Research_Manuscripts_v0.2.0.zip, SHA-256 aaf837a961f9fd790a419f4b6a59895b3fecdd328d15ab1354228d80f2f3fd3e. The base W09 PDF hash is 8b49708d156a5e50f6898284754352992bd4897ae0584a01f972964932d652d6. The source archive was checked against its internal manifest. This standalone selection reuses the W09 tables, citations, historical transcriptions, numerical reference outputs and finite code. The rational checker is the W09 subset of the earlier synthesis audit. The interval code adds stricter input validation and compares its outputs against the original receipt. Text and code changes have their own revision identity.

The additional cell list comes from [the 10 December candidate branch checkpoint](https://github.com/nousentllc/riemann-hypothesis/blob/a96e7937bb8ec22c4e63a8d7f2824393c7b9436b/research/uriel/experiments/fm06-dirichlet-grh/reports/technical/W09-Directed-Integer-Middle-v0.1.0/cells.json). Its SHA-256 is cd187bf0cc6ae9d63ccc1fe9d7935f74ec41d39329c85fee7d5bc9e021d71927. The verification script compares all twelve rows against the original exact CSV. The phase examples retain the ball enclosures from the 10 December review. The published primary sources and the historical GitHub run links appear in the bibliography.

No material from the other manuscripts, private correspondence, third-party PDFs, raw proof exports or software dependencies is required to build this PDF. The additional numerical checks do not resolve external specialist review, full verification of the final finite band or formal obligations for the analytic argument.
