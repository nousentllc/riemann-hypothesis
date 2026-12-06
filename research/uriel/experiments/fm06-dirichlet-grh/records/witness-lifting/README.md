# Bounded lifts of local quadratic nonresidues

For distinct odd primes p and q, take the kernel of the product of the two quadratic characters on the units modulo pq. A global unit is outside this subgroup exactly when its two local signs differ. For n = pq the program encloses log n in rational intervals to establish the integer floor of 2(log n)², then checks every positive representative up to that floor. It checks the Legendre symbols by square enumeration and Euler’s criterion.

| n | Factors | Cutoff | Least outside allowing nonunits | Least outside unit | Outside units preserving a least local nonresidue |
|---:|---|---:|---:|---:|---|
| 119 | 7 × 17 | 45 | 7 | 11 | 38 fixes 3 modulo 7, and 37 fixes 3 modulo 17 |
| 1,202,759 | 37 × 32,507 | 392 | 37 | 41 | None fixes 2 modulo either factor |

For the larger modulus, the first nonunit splits n and the bounded outside unit 41 exists. Requiring a lift to keep one of the least local nonresidues rules out every bounded outside unit in this example. It leaves open which other joint choices of residues admit a general quantitative construction. These are exact finite computations.

Run `python3 -B check_lifts.py` and compare stdout with [the saved output](results.json). The program uses the standard library. The reconciliation also recomputed the sign tests directly using modular exponentiation. [Source](check_lifts.py)
