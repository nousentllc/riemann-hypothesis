# Inside One Lean Kernel Call

**The Iowa Dirichlet Provider Replay** · Expanded technical report · Justin Candler · December 5, 2026

[Read the 46-page report](FM06-Inside-One-Lean-Kernel-Call-Expanded.pdf) · [Editable LuaLaTeX](FM06-Inside-One-Lean-Kernel-Call-Expanded.tex) · [Download the reproducibility package](FM06-Inside-One-Lean-Kernel-Call-Expanded-Reproducibility.zip) · [Package verification](distribution-verification.json)

The 41 numbered body pages follow the proof from export to the exact call active during a 23.15 GiB rise in resident memory. Chapters 2 and 3 adapt the prior Iowa experiments. Chapters 4–9 explain the two observers, test how well they identify a declaration, distinguish the early parse peak from the later acceleration, derive the mathematical argument in the targeted theorem, and specify the next controlled replay. The 128 GiB run supplies a declaration-level measurement. A stock verdict for the complete provider remains open.

The ZIP includes all analysis inputs used in this edition, historical comparison data, six regenerated plots, the small valid and invalid controls, build scripts, a file manifest and a reproduction guide. The public analysis uses a projection of the private raw event log. On the retained log, all three projection files were regenerated and matched byte-for-byte. The distributed PDF and six new figures also matched a clean rebuild from the ZIP. [Edition checks](verification.json)

The [three-page brief](../FM06-Inside-One-Lean-Kernel-Call.pdf) and [original evidence](../REPORT.md) remain available. The upstream theorem is pinned to the [community port, lines 96–120](https://github.com/leanprover-community/riemann-hypothesis/blob/507a75d91d131d627b380df4e32f6e9fb21dd067/src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FineJacquetSegmentLengthTwo.lean#L96-L120).

## Review amendments

The reviewed edition identifies the Nanoda checker and the host-memory stop, distinguishes the wrapper and supplementary sampler’s last observations, reports zero cumulative major faults and zero swap in all 4,645 logging observations, and points the five-root comparison to Chapter 2. Chapter 1 links the separate ERH argument in the Theorem 3 note. Chapter 9 records the scope of Claude’s review. All six regenerated plots and the clean PDF rebuild matched the files in the revised ZIP. [Earlier expanded edition](https://github.com/nousentllc/riemann-hypothesis/tree/5f96a3098a05ffdbd501f120a6ccc4b09eccfbea/research/uriel/experiments/fm06-dirichlet-grh/records/provider-declaration-logging/expanded-edition)
