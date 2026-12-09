# W10 / W08 prospective transport protocol — frozen before evaluation

Parent checkpoint: 552ce9b12976837b3fd0a288897dbff69697c638. This is a prospective extension of W08's retrospective M2; it is not a blind independent study or a claim about GRH. Prior all-order work at higher cutoffs is known but has not been used to tune these rates or the selected interval.

Train on all moduli 3..100000000; test once on all moduli 1000000001..2000000000 inclusive. Condition on the exact cutoff-47 quadratic witness support (signed fundamental discriminant D != 1 and all multiples n of C47(D)=|D| times the product of primes p<=47 with Kronecker(D,p)=-1). Count incidences (D,n), not distinct moduli; distinct cutoff-97 moduli are a descriptive secondary endpoint. For every tail prime p, M1 assigns 1/2 conditional survival to eligible witnesses, M2 assigns (survived+1)/(at_risk+2) from the frozen lower-band census. Ineligible primes p|n contribute factor 1. For each cutoff, sum products of these factors over *initial* witnesses, not over survivors selected using test outcomes. No re-fitting, early stopping, or cutoff selection on test data.

Primary cutoff 97: compare absolute prediction error of M1 vs M2 and report signed error, observed count, predicted/observed ratio (undefined if zero), and M2 improvement relative to M1. Secondary cutoffs 67, 79, 113 and all tail-prime counts; no iid/binomial inference across dependent witnesses. Zero-risk training cells default to 1/2 by the specified smoothing and are separately flagged. No uncertainty intervals from an iid model. Report any failure of the wheel-vs-direct control.

Frozen inputs: each row is prime, eligible at risk, eligible survived in training (integer counts).
```text
53 84754 36381
59 37515 16611
61 16800 7687
67 8000 3564
71 3692 919
73 950 391
79 399 129
83 133 62
89 62 35
97 35 5
101 5 4
103 4 0
107 0 0
109 0 0
113 0 0
```

Training cutoff-47 witness incidences: 86561; conductors: 16508; observed cutoff-97 incidences/distinct moduli: 5. Direct vs wheel candidate comparison through 100000 passed (3 candidates). Enumerator source SHA-256: 068155ed67863c8975ca3cc74dbc8758efe673377aa8ca4e51734c8ab9c1e8bc. Frozen rates text SHA-256: 0797555d386762c1efd586c817bbf96b60d7243507cfbd42b881241ee7008c96. Training output SHA-256: a6e6d3b0b1549c62e6bff6a1d1868520877c26d35bdab174f17ccc4a56cbd64a. All are local artifacts at freeze, not yet uploaded; test interval has not been evaluated in this continuation.

Acceptance: report complete domain accounting, exact incidence counts, model expectations (long-double arithmetic, not directed certificates), and control results even if M2 loses. Stronger validation against an independent implementation and the archived retrospective band is separate. No expansion of the all-order frontier.
