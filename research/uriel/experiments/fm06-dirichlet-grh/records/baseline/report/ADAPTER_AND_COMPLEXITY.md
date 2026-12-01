# Executable adapter and assurance boundary

The Python implementation in `scripts/miller_adapter.py` is new local research code. It supplies both a bounded exact-floor mode and a conservative integer mode. Its passing tests do not establish Python-to-Lean semantic refinement. The Lean wrapper in `lean/AllNaturals.lean` instead composes the recovered Miller implementation with explicit n<2, n=2 and even-number branches. It compiled with only the standard three axioms and its 28,573-declaration export passed both `con-ron --verified` and `leanchecker`; the Bach witness bound remains an explicit premise.

For odd n>1, write n−1=2^s d with d odd. The Python test checks a^d modulo n and then squares successively through exponent 2^(s−1)d. It rejects a base with gcd(a,n)>1 before modular exponentiation. This preserves the strong-test verdict: a nonunit cannot have a positive power equal to ±1. If a^e=±1 then a has an inverse, contradicting the gcd condition. Bases are 2≤a≤min(n−1,B); omitting base 1 is harmless because 1 always passes. Bounding bases by n−1 is essential for prime acceptance; testing base n would reject a prime.

Completeness direction: a prime accepts every tested base, by the strong probable-prime theorem. Soundness direction: under the small-witness hypothesis, an odd composite has a failing positive base below n and at most 2 ln²n. An exact floor or any certified larger integer cutoff includes it. Small and even inputs are settled without GRH. Composite rejection is unconditional; acceptance outside the special n=2 branch retains the witness-bound assumption until the full formal dependency chain is accepted.

## Exact cutoff

`lean/CertifiedCutoff.lean` adds an executable test taking a natural cutoff B and a Lean proof of its prime equivalence whenever `Nat.floor (2 * Real.log n ^ 2) ≤ B`, again under the Bach subgroup-bound premise. The theorem covers all n, including the small/even branches. Its exact-floor specialization compiled with only the standard three axioms. The real floor in this specialization is a specification; the executable function receives B. This does not prove that the Python rational computation supplies that B. The latter refinement remains open.

For n=2^k r, 1≤r<2, use ln n=k ln2+ln r. For 0≤t≤1/3,

ln((1+t)/(1−t)) = 2 Σ(j≥0) t^(2j+1)/(2j+1).

After m terms, the remaining positive tail is at most 2 t^(2m+1)/((2m+1)(1−t²)). All arithmetic is rational. Apply t=1/3 to ln2 and t=(n−2^k)/(n+2^k) to ln r. The code obtains rational L≤ln n≤U and accepts the cutoff only when floor(2L²)=floor(2U²). Precision doubles from 8 terms to a cap of 1024; unresolved cases raise an exception, never silently substitute a floating-point result. The returned numerator/denominator pairs use hexadecimal to avoid Python's decimal-string length restriction. The mathematical tail argument is written here; it has not been formalized in Lean in this run.

The conservative mode sets B=b² for b=bit_length(n). Since ln n<b ln2 and 2(ln2)²<1, B is sufficient. This is the existing Miller integer cutoff for positive n. It is not an assertion that b² equals floor(2 ln²n).

## Bit complexity

Let b be the input bit length and M(b) the cost of multiplying b-bit integers, with comparable modular-reduction cost. There are O(b²) bases and O(b) modular multiplications per base in the Python square-chain implementation. The arithmetic test costs O(b³ M(b)) bit operations, hence O(b⁵) with schoolbook multiplication, or approximately soft-O(b⁴) with fast multiplication. Euclidean gcd per base contributes at most O(b² M(b) log b), below the stated test bound. The implementation streams bases and needs O(b) bits for residues apart from language/runtime overhead. These are algorithmic bounds, not a formal runtime proof for CPython.

The pinned Lean `sppBool` recomputes binary exponentiation for each r instead of reusing the square chain. Its s repeated exponentiations yield a conservative O(b² M(b)) per-base bound and O(b⁴ M(b)) for all bases, rather than automatically inheriting the optimized Python bound. Formal evaluation cost and allocation behavior are not proved by its acceptance theorem.

Exact-floor precision is a separate cost. The rational m-term method uses numbers with O(mb) bits. A uniform polynomial upper bound for the required m was not established here; near-integer separation must not be assumed. The capped exact mode is total only as a result-or-explicit-failure procedure. The bit-length-square mode provides the elementary polynomial cutoff guarantee.

## Prior-art correspondence

The recovered `Miller/Test.lean` already proves an odd-input conditional equivalence using its integer cutoff. Zhu's `SPP.millerRabin_eq_true_iff` provides an existing square-chain equivalence and a separate liar-count theorem, on Lean 4.22.0. Reusing that code at the LLS Lean 4.36.0 pin requires porting and checking `val₂`/`oddPart` against Miller's factorization definitions. This task does not claim that correspondence is already machine-checked.

GRH-PrimeProver's pinned Python source uses floating log plus one for its cutoff. That is not a rational rounding certificate. Its optional supplied prime-base list is not checked for coverage: the local negative control accepts 2047 with [] or [127], while the default path rejects at base 3. This is a scoped input-validation defect candidate, not a counterexample to Miller's theorem or to default-path behavior. Its speedup tables mix measured timings and model/extrapolation entries; no independent performance superiority was established here.
