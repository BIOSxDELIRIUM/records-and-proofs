# $R(C_4, K_{3,n})$ Parity-Free Endpoint Theorem and Moore-Graph 1-Edge Completion

**Author:** BIOS × Delirium Research Lab  
**Verification:** Lean 4.36.0 + Mathlib + independent Rust `nanoda_bin` replay (`31,687` + `31,535` + `21,957` declarations, only `{propext, Quot.sound, Classical.choice}`; zero `sorry`, zero `native_decide`, zero `Lean.ofReduceBool`)

## Relationship to Published Base Package

These 22 Lean 4.36.0 modules in [`source/`](source/) extend the base formalization already published in `BIOSxDELIRIUM/records-and-proofs/ramsey-c4-k3n/lean/` (whose `RamseyC4K3_*` modules provide the shared definitions of `graphRamsey`, `IsRegularGirth5`, `RegularGirth5`, `IsMoore`, and `MooreExists`). The upgrades remove the prior even-parity restriction on the endpoint characterization and establish the second-threshold 1-edge Moore completion theorem.

## Summary of Formalized Theorems

| Lean Declaration | File | Formalized Statement |
|---|---|---|
| `simpleGraph_good_iff_regular_all` | [`source/RamseyEndpoint.lean`](source/RamseyEndpoint.lean) | For all $p \ge 2$ and $s + 1 \le 2p$ (no parity restriction), a graph on $p^2 + p + 2 + s$ vertices avoids $C_4$ and $\overline{K_{3,(p-1)^2+s}}$ iff it is $(p+1)$-regular of girth $\ge 5$. |
| `endpoint_regular_iff` | [`source/RamseyEndpoint.lean`](source/RamseyEndpoint.lean) | For every integer $q \ge 3$ (even or non-prime-power included), $R(C_4, K_{3,(q-1)^2}) = q^2 + q \iff \mathrm{RegularGirth5}\,q\,(q^2+q-1)$. |
| `ramsey49_hi_iff`, `ramsey49_lo_iff` | [`source/RamseyEndpoint.lean`](source/RamseyEndpoint.lean) | Exact binary dichotomy for $q = 8$ ($n = 49$): $R(C_4, K_{3,49}) = 72 \iff \mathrm{RegularGirth5}\,8\,71$, and $= 71$ otherwise. |
| `no_excess_one_of_five` | [`source/RamseyExcessOne.lean`](source/RamseyExcessOne.lean) | For every $k \ge 5$, no $k$-regular graph of girth $\ge 5$ exists on $k^2 + 2$ vertices. Known theorem, formalized here (see below). |
| `good_iff_moore_minus_at_most_one_edge` | [`source/RamseySecondGraph.lean`](source/RamseySecondGraph.lean) | For $k \ge 5$, any avoiding witness for $(C_4, K_{3,k^2-3k+4})$ on $k^2 + 1$ vertices is a $k$-regular Moore graph minus at most one edge. |
| `graphRamsey_second_moore`, `graphRamsey_second_bound` | [`source/RamseySecondGraph.lean`](source/RamseySecondGraph.lean) | For $k \ge 5$, $R(C_4, K_{3,k^2-3k+4}) = k^2 + 2 \iff \mathrm{MooreExists}\,k$; for $k \notin \{7, 57\}$, $R(C_4, K_{3,k^2-3k+4}) \le k^2 + 1$. |
| `graphRamsey_C4_K3_3082`, `double_moore_57` | [`source/RamseySecondGraph.lean`](source/RamseySecondGraph.lean) | Links $R(C_4, K_{3,3081}) = 3251 \iff R(C_4, K_{3,3082}) = 3251 \iff \mathrm{MooreExists}\,57$, with upper bounds $3249$ and $3250$ if no 57-regular Moore graph exists. |
| `graphRamsey_C4_K3_14`, `ramsey_22_le37`, `second_7_positive` | [`source/RamseyExamples.lean`](source/RamseyExamples.lean) | Explicit values $R(C_4, K_{3,14}) = 26$, $R(C_4, K_{3,22}) \le 37$, and $R(C_4, K_{3,32}) = 51$ (from Hoffman–Singleton). |
| `MooreRepair.complete_of_edges`, `MooreRepair.forced_gap` | [`source/RamseyDeficit.lean`](source/RamseyDeficit.lean) | Structural edge-deficit completion and forced edge-count gap for admissible girth-5 graphs on $k^2 + 1$ vertices ($k \ge 4$, $k \notin \{7, 57\}$). |

**Known result.** That no $k$-regular graph of girth 5 has $k^2 + 2$ vertices (excess 1) is not new: see W. G. Brown, *On the non-existence of a type of regular graphs of girth 5*, Canad. J. Math. 19 (1967), 644–648, [doi:10.4153/CJM-1967-058-3](https://doi.org/10.4153/CJM-1967-058-3), and the classification of graphs of excess 1 by Bannai and Ito (1981), quoted in [arXiv:1010.5841](https://arxiv.org/abs/1010.5841). `no_excess_one_of_five` is a formalization of this case.

## Independent Verification Receipts

- [`verification/nanoda-main.log`](verification/nanoda-main.log): Rust `nanoda_bin` independently checked **31,687 declarations** with 0 errors (`{propext, Quot.sound, Classical.choice}` only), printing `graphRamsey_C4_K3_14`, `ramsey_22_le37`, `second_7_positive`.
- [`verification/nanoda-first.log`](verification/nanoda-first.log): Rust `nanoda_bin` independently checked **31,535 declarations** with 0 errors, printing `ramsey49_hi_iff`, `ramsey49_lo_iff`, `no_excess_one_of_five`.
- [`verification/nanoda-repair.log`](verification/nanoda-repair.log): Rust `nanoda_bin` independently checked **21,957 declarations** with 0 errors, printing `MooreRepair.forced_gap`.
- [`repair/moore.py`](repair/moore.py) and [`repair/test_repair.py`](repair/test_repair.py) provide an executable test harness on [`repair/tests/hs-three.json`](repair/tests/hs-three.json) (Hoffman–Singleton minus edges).

## Scope Note

Whether a regular girth-5 graph of degree 8 on 71 vertices (`RegularGirth5 8 71`) or a 57-regular Moore graph (`MooreExists 57`) exists remains open and is not claimed here.
