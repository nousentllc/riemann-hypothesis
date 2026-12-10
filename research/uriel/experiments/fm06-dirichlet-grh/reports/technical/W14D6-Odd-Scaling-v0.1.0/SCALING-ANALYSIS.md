# W14D.6 — resource assessment and next-scale inventory

## Observed scale

20k: 19,998 slots, 5,969 pairs, 341.15 user seconds (148.90 data +192.25 proof), 7,907,640 KiB peak, eight approximately 2500-slot groups. Complete theorem accepted.

100k: all twenty groups passed, 99,998 slots, 28,183 pairs, 1862.23 user seconds (677.25 data +1184.98 proof), 8,447,164 KiB peak; 6,073,443 data source characters and 541,420 proof source characters. Aggregate separately judged. No timeouts in either group campaign.

User CPU per slot: 17.059 ms vs 18.623 ms, ratio 1.0916. Data user per slot 7.446 vs 6.773 ms; proof per slot 9.613 vs 11.850 ms. Data share 43.65% vs 36.37%. These are scope-specific measurements; group widths, budget caps and conductor magnitudes differ. They do not isolate a causal effect or establish asymptotic behavior. In particular, trial primality and modular arithmetic cost may grow for large conductor factors. No wall-runtime forecast for 10M.

## Exact next-scale numerical inventory

Independent shape-only enumeration at 1M yields 259798 admissible conductor/order pairs and 138354 distinct conductors across all 999,998 slots. Rank histogram {"1":197825,"2":50330,"3":10870,"4":768,"5":5}. A proposed 100-group fixed partition yields pair counts 2459–3077 per group, with 64-conductor local leaves. [Inventory](1M-PREFLIGHT.json). This counts necessary shapes, not verified actual budgets or Lean coverage; historical 10M N budget result is separate.

## Proposed next decision gate

Before a full 1M distributed execution, test fixed first, middle and last high-conductor groups with approximately 10,000 slots to measure actual data and proof compilation under the unchanged 600s/900s limits. Treat these only as resource pilots, not a substitute for the full domain. If memory/time budgets fail, shrink local modules and compile sequential submodules per runner with exact group-level composition. Reuse the established local-supplier theorem and decoder; no new classifier needed. Full 1M and 10M must still certify every slot/order and assemble actual imported proof modules. For the final 10M deployment, group/job count must respect runner constraints; hierarchical artifact composition should be introduced only after a measured need, and resource evidence retained. No automatic scientific claim from any estimate or job submission.
