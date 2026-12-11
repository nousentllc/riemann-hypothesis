# A Candidate Sharp Conditional Bound for Prime Generation of Multiplicative Groups

**W09 working manuscript v0.3.0 — 10 December 2026**  
Justin Candler, Nous Enterprises LLC. Author and independent specialist review remain pending.

Read [the full manuscript](pdf/FM06_W09_Sharp_Bound_v0.3.0.pdf). The editable entry point is [source/w09.tex](source/w09.tex). [CLAIM-LEDGER.md](CLAIM-LEDGER.md) records exact hypotheses and remaining obligations.

## What this revision changes

This revision integrates the accepted research state at commit c5ae4447953ae134066a84fc8ae36ff696061cf8:

- The finite theorem covers every modulus from 3 through 10,000,000, with a supplied generating natural cutoff and strictness above 3.
- A uniform arithmetic proof compares the LLS bound to the candidate sharp coefficient for every log(m) ≥ 58. The earlier 336-cell and far-tail checks remain as complementary evidence.
- The actual global composition supplies the finite and tail proof objects and invokes the checked LLS bridge under the explicit Dirichlet nonvanishing proposition.
- The accepted nonprincipal explicit formula retains zero multiplicities, both summability conclusions, the real cutoff and ratio weight, and the entire gamma family. Its domain is x ≥ 1 and 0 < a < 1/2.
- The v0.2.1 phase-domain correction, original twelve cells, finite split and numerical margins are retained.

The global result still requires **all twelve MiddlePremises and the precise GRH hypothesis**. No middle exclusion, proof of GRH, new Lean compilation, new independent proof-byte replay or external human review is claimed by this manuscript revision. The formal equality statement is about a supplied witness. The least-cutoff corollary is separately justified by ordinary minimality.

## Reading and source layout

The main text presents the mathematical argument. Appendix A maps the claims to accepted sources and gives the exact verification scope. Technical run identifiers, root inventories and source identities are kept there and in the evidence directory.

- source/: complete editable TeX and tables.
- checks/: retained numerical checks plus the v0.3.0 rational/interface check.
- evidence/: exact cell inputs, archived reference outputs and revision-check results.
- evidence/accepted-c5ae/: selected public source files, elaborated readbacks and terminal receipts from the pinned research branch.
- evidence/SOURCE-PROVENANCE.json: source URLs and hashes for those selected files.
- ERRATUM.tex: preserved v0.2.1 phase correction, retained for lineage.

This is a self-contained manuscript and bounded numerical-check package. It is not a complete Lean build tree. Full reproduction of the accepted gates requires their versioned dependency environment and archived proof artifacts, linked in the bibliography. Large proof exports, private correspondence and third-party source PDFs are not included.

## Reproduction

The numerical programs require Python 3, mpmath 1.3.0 and, for the Arb phase test, python-flint 0.9.0. The direct finite comparison requires a C++17 compiler. Building requires a configured pdfLaTeX and the packages listed in source/preamble.tex.

Run these commands from the package root:

    sha256sum -c SHA256SUMS
    python3 -m pip install -r requirements.txt
    sh verify.sh
    sh build.sh

The full verification script requires all dependencies and leaves stored reference outputs unchanged. The new bounded check may also be run alone:

    python3 checks/check_revision.py

It verifies exact rational tail constants, every middle cutoff against the accepted interface, all twelve smoothing parameters in the formal range, selected accepted source hashes and the explicit global-premise list. It does not compile Lean or prove a middle exclusion.

The build uses three passes and rejects unresolved citations/references and overfull boxes. A rebuilt PDF can differ bytewise across TeX environments. The supplied PDF carries the v0.3.0 title and author metadata.

## Checks actually rerun for v0.3.0

The following checks passed in this revision environment:

- Seven strict finite endpoint inequalities, 336 historical tail cells and the separate far-tail comparison; output matches the preserved reference.
- All twelve middle cells with the independent elementary mpmath interval implementation; exact output numbers match the v0.2.0 reference.
- Direct subgroup generation for 22,899 finite moduli and 82,020 finite-rank comparisons; output matches the preserved reference.
- The new exact rational tail and source-interface reconciliation.
- A three-pass TeX build and rendered-page inspection.

The original Arb phase script was not rerun here because python-flint was unavailable and the dependency installation did not complete. Its source, two-precision reference output and exact phase-counterexample evidence are retained. The phase restriction and paired/quadratic inequalities were reviewed mathematically; this is not represented as a fresh Arb execution. See evidence/REVISION-CHECKS.json for the bounded verification record.

## Lineage and review boundary

The base is the corrected W09 v0.2.1 source package. Its broader predecessor was FM06_Research_Manuscripts_v0.2.0.zip (SHA-256 aaf837a961f9fd790a419f4b6a59895b3fecdd328d15ab1354228d80f2f3fd3e). The original W09 v0.2.0 PDF hash is 8b49708d156a5e50f6898284754352992bd4897ae0584a01f972964932d652d6.

The current manuscript advances the integration and exposition of accepted results; it does not treat numerical agreement as proof of analytic applicability. The remaining mathematical work is the principal comparison, reflected quantitative estimates, exact defect and conductor substitutions, and all twelve uniform exclusions. Specialist review and independent replay of the actual analytic/global proof values remain separate requirements before any stronger publication claim.
