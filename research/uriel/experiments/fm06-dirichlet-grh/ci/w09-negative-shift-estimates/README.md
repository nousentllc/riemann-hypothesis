# W09 negative-shift estimates: candidate proof packet

Status: prepared source, not yet compiled or accepted. No accepted source was edited. Three roots group the elementary geometry, gamma head/tail geometry, and direct application of an existing pair bound. There is no claim of an explicit formula, interchange of a sum and an integral, analytic continuation, or closure of a `MiddlePremises` field.

## Exact assumptions and targets

| Root | Assumptions | Conclusion |
| --- | --- | --- |
| `FM06.W09.NegativeShift.zeroGeometry` | `a : Real`, `0<a<1/2`, `rho : Complex`, `rho.re=1/2` | `2-a>1`, `Re(rho+a)<1`, `rho+a != 0`, and `norm(rho)<=norm(rho+a)`. |
| `FM06.W09.NegativeShift.gammaGeometry` | `0<a<1/2`, natural parity `kappa=0 or 1`, natural `k` | `Re(a-(2*k+kappa))<1`, nonvanishing, and `norm(a-(2*k+kappa))>=k` when `k>=1`. At `k=0`, nonvanishing treats the finite head for both parities. |
| `FM06.W09.NegativeShift.pairDomination` | Universally quantified `x>0`, `0<a<1/2`, and the preceding critical-line or parity hypotheses | One nonnegative constant from `LLS.LogAux.integral_norm_lpair_le` bounds each shifted point's pair integral by `C*x^2/norm(w)^(3/2)`. This is a pointwise bound, not summability of the complete family. |

The critical-line equation is a hypothesis on a complex number. This packet does not infer it from GRH. When applying it to completed-L zeros, the existing GRH-dependent critical-line theorem is still required.

## Pinned dependency and proof idioms

Import the exact accepted `LLS.Analytic.Log.Identity` object and its dependency closure from analytic run [48534115645](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48534115645), source `eda88c2b86b05a9ea6a79a5aa2e5e928b45b6bfd`. The environment is Lean 4.35 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`; use the accepted prepared-source inventory and object digests instead of substituting a new upstream build. The accepted source snapshot is under `../analytic-candidate/accepted-48534115645/analytic/sources`.

The norm monotonicity proof follows `LLS/L1/ShiftAux/Deriv.lean`'s `norm_le_norm_sub`: rewrite `Complex.norm_def` and `Complex.normSq_apply`, apply `Real.sqrt_le_sqrt`, then use the critical-line equation and real polynomial inequalities. The gamma-tail estimate uses `Complex.abs_re_le_norm`. The pair bound is a direct application of the exact accepted declaration in `LLS/Analytic/Log/Identity.lean`.

All twelve frozen W09 parameters lie between exact `11/50` and `23/50`; the original input identities and readback are recorded in `../analytic-candidate/EXPLICIT-FORMULA-START.md`. The 27-cell study is separate.

## Intended acceptance gate

Compile the new module and then `W09NegativeShiftAudit.lean` against the exact accepted dependency objects; inspect all three printed types and transitive axioms. Allowed standard axioms are only `propext`, `Classical.choice`, and `Quot.sound` (subsets are permitted). Reject any added axiom, admitted proof, missing or duplicated audit target, and Lean error. No `sorry`, `admit`, custom `axiom`, or `native_decide` appears in the candidate.

No Lean compilation, numerical rerun, or hosted workflow was launched by the preparing agent. A later successful compile would accept only the three displayed estimates and their exact assumptions.
