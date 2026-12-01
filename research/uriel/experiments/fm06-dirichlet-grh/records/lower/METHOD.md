# One Sieve, Many Schedules

FM-06 W03 · Research method · 1 December 2026

## Target and prior checkpoint

The prior checkpoint proves the original finite fields for chunks 11–14. The Bach and Miller applications each retain eleven native-computation axioms and their explicit Dirichlet nonvanishing premise. This investigation reuses that verified source and targets the original checker fields immediately below it.

The pinned LLS revision is `649ccd812871bba1c41e7a9783ac267d4bdce574`. Each interval uses the original schedule, precision 1024 and width 10. The release record fixes the preceding source and checker binary hashes. The ledger for this investigation records the actual local imports and additional checker-input files.

## Divisor bounds with a short list of exceptions

For nonnegative integer charges $w_p$ and at most $k$ selected terms, the selected sum is at most

$$k t + \sum_p \max(0,w_p-t)$$

for every natural threshold $t$. Lean proves this inequality for an arbitrary list and selection. The checker chooses the charge in position $k+1$, defaulting to zero when the suffix is shorter. This choice needs no sortedness assumption in the proof. For the pinned tables, the charges are in descending order.

The recursion examines a suffix of the weight table and records the exact selected charge from the consumed prefix. When it assumes that a prime divides $q$, it adds that prime’s charge, reduces the remaining cardinality by one, and strengthens its known divisor when coprimality permits. The other child omits the charge. A branch stops if the charged prefix plus the suffix bound meets the budget, the remaining interval contains at most one multiple of the known divisor, or the remaining cardinality or list is empty. Lean proves the candidates contain every modulus in the original interval whose divisor charge exceeds the budget. Repeated leaves can yield the same modulus. The computed list is allowed to repeat it.

The family uses the smallest integer cutoff budget among the original rows with that cutoff. The shortlist is filtered by the actual divisor charge and compared with explicit Lean literals. The local generator certificate resolves each surviving modulus. An independent segmented sieve adds every prime charge at all its multiples and saves the maximum and exceptional moduli per original row. It performs no bounding-tree search. This is a numerical cross-check of the certificate data.

## Exact row verification

For each scheduled row, the source supplies both endpoints and the bit lengths of their 1024th powers. Lean checks the two power inequalities identifying each logarithm and recomputes the rational lower and upper logarithms. It verifies the original cutoff, the leading rational guards, membership of the row in the family’s interval and the direction needed for the budget transfer from the family endpoint. A single `List.all` proof covers the row literals in each family. The `all_accepted` bridge applies the upstream Boolean check and its divisor or generation disjunction.

The final schedule links every row to its predecessor with the original reciprocal-width rule. It checks the terminal endpoint and strict fuel slack. The full field, its range consequence and the row-count theorem are exported from the assembled schedule.

## Generator-lifting witnesses

At each CRT stage $m \to mn$, a candidate multiplier is a word over the upstream allowed primes. Its product is coprime to $q$ and congruent to 1 modulo $m$. To match a target unit $a$, let $u$ be the partial word’s image modulo $n$. The next word needs image $u^{-1}a$ modulo $n$. Lean constructs these units in `ZMod n` and uses the inverse to reduce the local check to one projection per unit residue. The earlier all-pairs certificate remains available for comparison.

For smaller chunks, a further variant uses a short list of seed words. The pinned work-list search checks their images only modulo the new prime power. The earlier exact reachability characterization transports the local computation to a closure statement about admissible words. The intermediate products retain the congruence modulo $m$. CRT combines the congruences, and the result implies the pinned full `checkGen` call after all prime powers have been joined. The numerical seed search branches by exact subgroup expansion and maintains congruences using integer arithmetic.

## Early negative controls

The first rendered family proof compared the literal candidate list exactly but deduplicated only the list of proof cases, which left a disjunction with repeated terms. Lean rejected it. The repaired generator preserves the multiplicity of the candidate list when rendering its case proof. A separate early proof of the seed-lifting lemma left two elementary modular identities open. The logs distinguish those failed drafts from the accepted declarations.

## Reading the evidence

The named run receipts contain theorem types, printed axiom lists, checker outputs, exit codes, byte counts and elapsed and CPU measurements. Proof export acceptance concerns the exact roots named in each receipt. A verified con-ron refusal at a retained native axiom has its own disposition. The numerical surveys for other chunks are candidate data. The schedule results identify which full original fields have been assembled and independently checked.
