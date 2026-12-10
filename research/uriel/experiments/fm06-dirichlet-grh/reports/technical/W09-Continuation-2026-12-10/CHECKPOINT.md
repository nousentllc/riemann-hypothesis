# W09 continuation restart checkpoint

Updated 10 December 2026, 07:49:35 EST. Read [CHECKPOINT.json](CHECKPOINT.json) and the [current research ledger](../../../RESEARCH-LEDGER.md) together with the exact receipts. This checkpoint replaces the crashed-chat pending state.

**W09 continuation · 10 December 2026.** Lean accepted the actual full100 finite proof joined to the uniform-tail proof, with equality at modulus three, strictness above three, and the sharp-coefficient equivalence. The exact GRH-to-`LLSOutside` bridge, three conductor-saving lemmas, and three grouped negative-shift support lemmas also passed. The literal GRH-specialized global join in run 48535167521 ended without acceptance after the hosted runner lost communication. Its final compile produced no retained verdict or proof artifact; the separately accepted finite/tail result and GRH bridge remain distinct accepted results. The twelve middle-cell exclusions remain open. Stock Lean and source-built verified con-ron independently accepted one unchanged export containing the two unconditional roots `tailArithmetic` and `noStrictAtThree`; that replay does not cover the new global roots. The million-domain stream is preserved, but its bounded diagnostic replay remains incomplete.

## Resume from here

- Actual full100 finite/tail composition: run [48528784090](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48528784090), source `58f2afbdaf05d0d03498ac38f64559a072f4ac03`, terminal PASS including resource cleanup.
- Exact GRH-to-LLS bridge and conductor saving: run [48534115645](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48534115645), source `eda88c2b86b05a9ea6a79a5aa2e5e928b45b6bfd`, both jobs PASS.
- Negative-shift support: run [48544998650](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48544998650), source `c68f51eaa16cd322173f6f7a7cae382eb8e3da67`, three grouped roots K PASS; initial cast failure retained separately.
- Literal GRH global join: run [48535167521](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48535167521), source `66e596421b8014ecbec10ab7ef3fe4249d018b1f`; NOT ACCEPTED; terminal failure, no final proof artifact.
- Independent proof replay accepted for the two unconditional roots only: run [48528340023](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48528340023).
- Million-domain replay: original cancelled attempt retained; exact raw stream recovered; 300-second source-built diagnostic remains incomplete.

## Mathematical next step

Use [MIDDLE-ROADMAP.md](MIDDLE-ROADMAP.md) and [EXPLICIT-FORMULA-START.md](EXPLICIT-FORMULA-START.md). The first real open implication is the real-cutoff smoothed explicit formula at negative shift `-a`, followed by the exceptional-prime estimates and twelve exact exclusions. Existing annihilator/primitive-descent and conductor-saving results are already available. GRH remains the explicit nonvanishing proposition written in the ledger.

## Evidence and reports

[PDF](FM06_W09_Continuation_2026-12-10.pdf) · [TeX](FM06_W09_Continuation_2026-12-10.tex) · [Detailed continuation](CONTINUATION.md) · [Exact initial archives](evidence/CUSTODY.json) · [Exact connection archives](evidence-connections/CUSTODY.json) · [Million diagnostic](million-replay-probe/README.md).

Keep failed source attempts and their original statuses. No pending job, numerical cell check, archive hash, or successful small-root replay supplies an unproved middle exclusion.
