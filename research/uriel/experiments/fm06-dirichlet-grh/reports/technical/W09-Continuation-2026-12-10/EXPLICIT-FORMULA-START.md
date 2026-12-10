# Next explicit-formula contract

Status: source investigation with an execution update, 10 December 2026. Three elementary support roots have now been accepted, as recorded below. The shifted explicit-formula identity, real-cutoff interpolation identities, family summability and integral interchange, and every `MiddlePremises` analytic field remain open. No accepted numerical input was changed.

## Execution note — 10 December 2026

The original source-only proposal is retained byte-for-byte as [EXPLICIT-FORMULA-START-proposal.md](receipts/source_review/EXPLICIT-FORMULA-START-proposal.md), SHA-256 `7db5166da63b427a3013a96e34d9a68c57f2492eff73c5db0af98f47cba2086b`.

The subsequent elementary-support run [48544998650](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48544998650), source `c68f51eaa16cd322173f6f7a7cae382eb8e3da67`, accepted these three grouped roots in `FM06.W09.NegativeShift`:

- `zeroGeometry`: for `0<a<1/2` and `rho.re=1/2`, contour safety `2-a>1`, the shifted-point real-part bound and nonvanishing, and `norm(rho)<=norm(rho+a)`.
- `gammaGeometry`: for `0<a<1/2`, parity `kappa=0 or 1`, and natural `k`, real-part control and nonvanishing of `a-(2*k+kappa)`, plus the tail norm bound by `k` when `k>=1`.
- `pairDomination`: a uniform pointwise bound obtained from the existing pair-integral estimate under the preceding explicit critical-line or parity hypotheses.

The [terminal receipt](receipts/negative_shift_estimates/verdict.json) records only the standard three axiom dependencies. The critical-line equation is still an input to these estimates; this gate does not derive it from GRH. It supplies no family summability, sum/integral interchange, shifted explicit-formula identity, real-cutoff transport identity, middle-cell exclusion, or independent replay verdict. The first failed normalization attempt is retained separately in the continuation report.

The original source analysis below remains useful. Its recommended next packet has been revised to reuse these accepted estimates and target the genuinely open composition and convergence steps.

## Evidence and target

The inspected prepared sources are in `accepted-48534115645/analytic/sources/`. They belong to accepted analytic run [48534115645](https://github.com/nousentllc/riemann-hypothesis/actions/runs/48534115645), protocol source `eda88c2b86b05a9ea6a79a5aa2e5e928b45b6bfd`. Exact prepared-file identities are recorded in `accepted-48534115645/analytic/prepared-source-inventory.json`; use these identities for a follow-on build, because compatibility patches distinguish them from upstream source. Upstream pins are LLS `649ccd812871bba1c41e7a9783ac267d4bdce574` and Erdos985 `9538edb73dc72c8fdc04b4e0df076c8930ee2fba`; the accepted environment is Lean 4.35 with Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.

The W09 target is the real-cutoff sum

\[
 S_\chi(x)=\sum_{1\le n<x}\Lambda(n)\chi(n)(n/x)^a\log(x/n),\qquad x>1,\quad0<a<1,
\]

with kernel `x^s/(s+a)^2`, its zero and trivial-zero terms, and the reflected logarithmic derivative. The paper uses `sigma = 1+a`; the existing shifted theorem uses a different shift parameter. Below write the latter as **tau**, with desired value `tau = -a`, to avoid conflating them. See the [pinned W09 source](https://github.com/nousentllc/riemann-hypothesis/blob/8f5dd5fa3c2b69c8ffb8a5b6f67db03128cde1f3/research/uriel/experiments/fm06-dirichlet-grh/reports/research-synthesis-v0.2.1-w09/packet/source/w09.tex).

## Exact reusable declarations

| Declaration and pinned source | What it provides; remaining restriction |
| --- | --- |
| [`LLS.ShiftLogAux.shifted_identity`](https://github.com/senamakel/lls-grh/blob/649ccd812871bba1c41e7a9783ac267d4bdce574/LLS/L1/ShiftAux/Identity.lean) | Primitive nonprincipal character, explicit `Erdos985.DirichletLNonvanishingRightOfHalf`, natural cutoff at least 1, and **tau > 1**. Exact log-weighted identity for coefficients `Lambda(n) chi(n) n^(-tau)`, plus summability of zero/gamma families. This is the relevant starting theorem. |
| `LLS.ShiftLogAux.Rw`, same file | Already accepts real `x`: `x^w/w^2 - log(x)/w - 1/w^2 - log(x)/(2-w)`. The identity is paired at the safe point `2+tau`; its remaining logarithmic derivative is evaluated there. |
| [`LLS.LogAux.perron_log_weighted`](https://github.com/senamakel/lls-grh/blob/649ccd812871bba1c41e7a9783ac267d4bdce574/LLS/Analytic/Log/Perron.lean) | Natural-cutoff log Perron identity, assuming `Summable (fun n => norm(b n) / n^2)`. Its low-level `lkern`, `perron_log`, and `integral_lkern` already use real positive arguments. The natural cutoff enters the finite-support packaging. |
| [`LLS.LogAux.integral_lpair`, `integral_norm_lpair_le`](https://github.com/senamakel/lls-grh/blob/649ccd812871bba1c41e7a9783ac267d4bdce574/LLS/Analytic/Log/Identity.lean) | Pair integral is already real-cutoff for `x >= 1`, `Re(w) < 2`, `w != 0`. The domination theorem is narrower: `Re(w) < 1`, with bound `C*x^2 / norm(w)^(3/2)`. This distinction matters at negative shift. |
| [`Erdos985.Analytic.PerronAux.perron_of_mellin`, `hasMellin_log_P`](https://github.com/senamakel/erdos-985/blob/9538edb73dc72c8fdc04b4e0df076c8930ee2fba/Erdos985/Analytic/Perron/Mellin.lean) | Real positive inverse-transform input; Mellin convergence, the transform identity, vertical integrability, and continuity at the inverse input are explicit hypotheses. `hasMellin_log_P` gives the transform `-1/(s+a)^2` when `-1 < Re(a)` and `0 < Re(s)+Re(a)`. Useful for a direct real shifted kernel specialization. |
| [`LLS.ShiftAux.shift_identity`](https://github.com/senamakel/lls-grh/blob/649ccd812871bba1c41e7a9783ac267d4bdce574/LLS/Analytic/Shift/Identity.lean), [`Erdos985.Analytic.explicit_formula`](https://github.com/senamakel/erdos-985/blob/9538edb73dc72c8fdc04b4e0df076c8930ee2fba/Erdos985/Analytic/ExplicitFormula/Identity.lean) | Reusable Hadamard/Perron architecture, but these package Cesaro-type weights, not the W09 log kernel with parameter `a`. They are not direct statement adapters. |

## H1 — extend the existing paired proof directly

This is the most concrete route. Two independent restrictions need separate lemmas: the real cutoff and the negative shift. The existing proof has more usable range than its statement advertises:

1. With `tau = -a`, the contour still evaluates `L'/L` on `Re(s) = 2-a > 1`. Absolute convergence of the twisted von Mangoldt series and the nonvanishing needed on this line remain available for every `0<a<1`.
2. Under the explicit GRH proposition, a completed-L zero has real part `1/2`. Thus `w = rho+a` satisfies `Re(w) = 1/2+a < 3/2 < 2` and `norm(rho) <= norm(rho+a)`. The pair-integral evaluation applies already. The existing domination theorem applies unchanged only when `a<1/2`; the full paper range needs a bound uniform on `Re(w) <= 3/2`, or another bound with explicit distance from the line `Re=2`. This is a concrete estimate obligation, not a new contour singularity.
3. Gamma terms become `w_k = a-(2k+kappa)`. Handle `k=0` separately: it is nonzero for both parities when `0<a<1`. For `k>=1`, `abs(2k+kappa-a) >= k` supplies a summable tail comparison. The old stronger `k+1 <= norm(w_k)` estimate cannot simply be reused.
4. Generalize only the cutoff packaging in `perron_log_weighted` to a real `x>1`, using a finite support such as `1 <= n <= floor(x)`. Equality at an integral endpoint contributes zero because `log(1)=0`. The integral kernels already support real `x`.

**First useful target:** a real-`x`, negative-shift paired identity, with summability, for primitive nonprincipal `chi`, explicit GRH, `x>1`, and `0<a<1/2`, covering the controlling twelve-cell route. Extending this to every `0<a<1` is optional and would require the wider domination estimate described above. Its right side should retain `Rw x (rho+a)`, `Rw x (a-(2k+kappa))`, and the derivative at `2-a`. Multiplying by `x^(-a)` then gives the exact W09 finite sum. Separately derive the paper's unpaired/reflected-derivative form, prove its bounds, and connect the principal/zeta comparison. A paired identity by itself does not close a cell or validate the numerical budget.

**The controlling twelve-cell route needs no wider pair bound.** A subsequent source-only readback of the original v0.2.1 inputs confirmed that every fixed parameter satisfies `0<a<1/2`. The exact minimum is `0.22 = 11/50` (cell 12); the maximum is `0.46 = 23/50` (cell 1). Hence shifted zeros satisfy `Re(rho+a) <= 0.96 < 1`, within the existing `integral_norm_lpair_le` hypothesis. A first theorem restricted to `0<a<1/2` covers every controlling cell. The elementary gamma head/tail geometry is now accepted as recorded above. Family summability, negative-shift composition, real cutoff, and downstream inequalities remain obligations.

This readback used the original report packet at commit `b915a5bdef1d00e1379867323b5aa511c550226c`:

- [`evidence/middle-exact-inputs.csv`](https://github.com/nousentllc/riemann-hypothesis/blob/b915a5bdef1d00e1379867323b5aa511c550226c/research/uriel/experiments/fm06-dirichlet-grh/reports/research-synthesis-v0.2.1-w09/packet/evidence/middle-exact-inputs.csv): Git blob `37799751815fc7694c27ffdaeeb7b4e0b1c674ba`; SHA256 `874b12a740fbb773b646bf2009d233d8540f62e3b6fcb98647adbc7fbb5ee329`.
- [`evidence/cells.json`](https://github.com/nousentllc/riemann-hypothesis/blob/b915a5bdef1d00e1379867323b5aa511c550226c/research/uriel/experiments/fm06-dirichlet-grh/reports/research-synthesis-v0.2.1-w09/packet/evidence/cells.json): Git blob `5d7477ff00ea2c30d95a4f9ea9563580bfc239ea`; SHA256 `cd187bf0cc6ae9d63ccc1fe9d7935f74ec41d39329c85fee7d5bc9e021d71927`.

The exact twelve input strings, in cell order, are `0.46`, `0.448`, `0.432`, `0.42000000000000004`, `0.398`, `0.34`, `0.36600000000000005`, `0.34400000000000003`, `0.326`, `0.31`, `0.29200000000000004`, and `0.22`. The retrieved CSV and JSON agree exactly, including the longer decimals; their hashes match the packet checker's pinned input hashes. Comparing these finite decimals as rational numbers establishes the parameter range. No numerical enclosure was rerun or input altered. This finding concerns the original twelve cells only, not the separate 27-cell study.

## H2 — analytic continuation in the shift

The present theorem is a pointwise identity for real `tau>1`. An identity theorem would additionally require a complex-shift formulation, holomorphy or meromorphy on a suitable connected domain, and locally uniform convergence of the zero and gamma sums. The existing pointwise summability proof is insufficient.

There is a particularly concrete trap: `Rw x w` has a removable singularity at `w=0`, with limit `(log(x)^2-log(x))/2`. Its current Lean expression uses totalized division and evaluates at zero to `-log(x)/2`; that is not the limiting value. Any continuation through a coincident zero or gamma pole must define and prove the correct removable extension, or explicitly avoid those points and justify the domain. Real-cutoff transport is still a separate issue. H2 therefore introduces more infrastructure than H1; it is not a shortcut justified by the existing theorem.

## H3 — exact natural-to-real transport

The cutoff obstacle has an elementary solution independent of characters and GRH, but plain scaling is insufficient. For arbitrary complex coefficients `b_n`, fixed real `a`, and `x>=1`, define

\[
 T_a(x)=\sum_{1\le n<x}b_n n^a\log(x/n),\quad
 S_a(x)=x^{-a}T_a(x),\quad
 A_a(N)=\sum_{1\le n\le N}b_n n^a.
\]

If `N=floor(x)>=1`, then finite-sum algebra and the logarithm product rule give

\[
 T_a(x)=T_a(N)+\log(x/N)A_a(N),
\]
\[
 S_a(x)=(N/x)^aS_a(N)+x^{-a}\log(x/N)A_a(N).
\]

The correction term generally does not vanish. It can be eliminated using the adjacent integer cutoff:

\[
 T_a(N+1)-T_a(N)=\log((N+1)/N)A_a(N).
\]

With `theta = log(x/N)/log((N+1)/N)` this yields the exact identity

\[
 x^aS_a(x)=(1-\theta)N^aS_a(N)+\theta(N+1)^aS_a(N+1),
 \qquad0\le\theta<1.
\]

Equivalently, `S_a(x) = (1-theta)(N/x)^a S_a(N) + theta((N+1)/x)^a S_a(N+1)`. For any fixed natural `N>=1`, the same formula holds throughout the closed interval `N<=x<=N+1`, now with `0<=theta<=1`. At `x=N+1`, the extra endpoint term is zero, so all three unnormalized sums can be expressed over the common finite index set `1<=n<=N`. This proves the interpolation by finite-sum distribution and `log(x/n)=log(x)-log(n)` for positive `x,n`.

These are mathematical derivations proposed for formalization, not accepted Lean lemmas. They handle integral endpoints because the endpoint weight vanishes. They still require the **negative-shift** identity at both integer cutoffs. Moreover, interpolating the entire explicit-formula right side does not replace individual `N^rho` and `(N+1)^rho` terms by `x^rho`; obtaining the original W09 constants needs a further identity or fresh bounds for the interpolated expression.

Another admissible redesign chooses the natural smoothing cutoff `x=y+1` for a cell's natural prime cutoff `y`: for integer primes, `p<x` is exactly `p<=y`. This avoids real-cutoff transport, but changes weights and the analytic budget. It requires new exact numerical enclosures before any positivity or cell acceptance claim.

## Recommended next proof packet

Reuse the now-accepted `zeroGeometry`, `gammaGeometry`, and `pairDomination` roots with their exact hypotheses. The next independently audited statements should establish: (i) real log-Perron packaging; (ii) the completed-L-zero critical-line instantiation under the explicit GRH proposition, zero/gamma-family summability, and the justified sum/integral interchange; (iii) the paired negative-shift identity for `0<a<1/2` with explicit summability and GRH. The accepted pointwise bound does not itself prove these family or interchange results.

A wider pair estimate is optional for a future theorem covering all `0<a<1`; it is unnecessary for the fixed twelve-cell route. H3's finite-sum transport remains a useful independent lemma and fallback that has not been accepted by Lean. Keep the reflected derivative, zeta comparison, obstruction-defect bound, conductor-saving substitution, and exact cell contradiction as separate downstream obligations. No `MiddlePremises` field should be counted closed until that complete implication has been accepted.
