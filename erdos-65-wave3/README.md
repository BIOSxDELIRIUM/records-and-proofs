# Erdős Problem #65(ii) — Stationary-Coboundary Minimum-Counterexample Order Bounds and $D = 9$ Sharpness

**Author:** BIOS × Delirium Research Lab  
**Problem Status on [erdosproblems.com/65](https://www.erdosproblems.com/65) (as of 2026-12-31):** **`open`** (Problem #65 asks about the reciprocal sum of cycle lengths $s(G) = \sum_{L} 1/L$ in graphs of average degree $2k$, and specifically in part (ii) whether every graph with $n$ vertices and $e \ge 3n - 9$ edges—or minimum degree / girth hypotheses in the minimal counterexample reduction—satisfies $s(G) > 5/12$ or stronger asymptotic bounds; Problem #65 itself remains **open** and is NOT solved here).

**Verification:** Zero-Mathlib Lean 4.36.0 + `leanchecker` + `leanchecker-paranoid` + Rust `nanoda_bin` (`3,030` declarations checked / `215,006` export lines, `0` errors, only `{propext, Classical.choice, Quot.sound}`; zero `sorry`, zero `native_decide`, zero `Lean.ofReduceBool`) + exact Python `Fraction` infinite-orthant partition audit ([`verify_erdos65_wave3.py`](verify_erdos65_wave3.py), zero floats in checks).

## Honest Statement of What Is Proved (and Relation to Related Public Work)

- **What IS proved in this package:** Conditional lower bounds on the order $n$ of any hypothetical minimal counterexample graph $G$ with girth $g \ge 12$, $e \ge 3n - 9$, and $s(G) \le 5/12$:
  - **General order bound:** $n \ge 82,805$ (`T_H(82800, 209) = 36269402681488831 / 438012000000 > 82804`, and Row-A handles $\Delta \ge 300$);
  - **Nonbipartite order bound:** $n \ge 82,824$ (via all 171 `(s, length)` cases of the `outside` argument + irregular Moore checks at $s \in \{16, 17, 18\}$);
  - **Nonbipartite 4-core order bound:** $|V(\text{4-core})| \ge 84,068$ (via `odd` girth analysis for $g \in \{25, 27, 29, 31, 33\}$ and $g \ge 35$);
  - **Exact sharpness of the chord-cover cycle-length bound at $D = 9$:** universal family for $M \ge 13$ and explicit graph $C_{52} + \{(0, 21), (30, 51)\}$ (54 edges, 6 total simple cycles of lengths `{12, 22, 22, 32, 32, 52}`, every edge covered by a cycle of length $\le 22$).
- **What is NOT proved here:** Erdős Problem #65 (and #65(ii)) remains **open** unconditionally. Moreover, note the clear trust-boundary separation below between the Lean 4.36.0 kernel proofs and the exact rational Python infinite-orthant partition.
- **Comparison with related public work:** Separate public work in [`rolottr/erdos-65-reciprocal-cycle-lengths`](https://github.com/rolottr/erdos-65-reciprocal-cycle-lengths) proves a distinct conditional theorem (that graphs with $e \ge 3(n-3)$ edges and maximum cycle length $\le 34$ satisfy $s(G) \ge 5/12$). By contrast, this package does not restrict the maximum cycle length and instead certifies stationary-coboundary order lower bounds ($n \ge 82,805$) and the $D = 9$ chord-cover sharpness family.

## Trust-Boundary Separation: Lean 4.36.0 vs Exact Python `Fraction`

1. **Formalized in Zero-Mathlib Lean 4.36.0 + `leanchecker` + `leanchecker-paranoid` + `nanoda_bin`** ([`erdos65_wave3_lean436/Solution.lean`](erdos65_wave3_lean436/Solution.lean) and [`erdos65_wave3_lean436/Erdos65Wave3/`](erdos65_wave3_lean436/Erdos65Wave3/Core.lean)):
   - `erdos65_light_and_bootstrap`: exact rational arithmetic for `light_min = 2999232/2875 > 1043`, $\Delta \ge 209$, and Row-A order bootstrap $728 \to 1044 \to 81401 \to 82800$.
   - `erdos65_monotonicity_universal`: universal monotonicity inequalities for `T_heavy` ($209 \le \Delta \le 300$), `T_rowA`, $p$-slope ($1 \le v \le 82823$), and `short(t)`.
   - `erdos65_order_82805`: exact rational `T_H_82800 = 36269402681488831/438012000000 > 82804` and `T_rowA 82800 300 0 > 82804`.
   - `erdos65_nonbipartite_82824`: all 171 `outside` cases (`checkAllOutsideCases = true`) plus irregular Moore checks for $s \in \{16, 17, 18\}$.
   - `erdos65_nonbipartite_4core_84068`: `oddBase = 949/7920` and `checkOddGirth` for $g \in \{25, 27, 29, 31, 33\}$ and $g \ge 35$.
   - `erdos65_gap_d9_universal_family`: universal $D = 9$ sharpness family for all $M \ge 13$.
   - `erdos65_gap_d9_concrete_c52`: exhaustive 64-subset simple-cycle enumeration over the 6 contracted edge classes of $C_{52} + \{(0, 21), (30, 51)\}$ (`GapD9.lean`; full vertex-level DFS cycle enumeration on the 52-vertex graph runs in `verify_erdos65_wave3.py`).
   - See [`verification/VERIFICATION_RECEIPT.json`](verification/VERIFICATION_RECEIPT.json), [`verification/nanoda.log`](verification/nanoda.log), and [`verification/VERIFICATION_RECEIPT_ERDOS65_LEAN436.json`](verification/VERIFICATION_RECEIPT_ERDOS65_LEAN436.json) (`leanchecker rc=0`, `leanchecker-paranoid rc=0`, `nanoda_bin rc=0`, `3,030` declarations checked / `215,006` export lines, 3/3 negative controls in `neg_controls/` strictly rejected).
2. **Verified in Exact Python `Fraction` Arithmetic (outside Lean kernel)** ([`verify_erdos65_wave3.py`](verify_erdos65_wave3.py) + [`heavy.json`](heavy.json)):
   - Exact iterative infinite-orthant partition over $(D_1, \dots, D_6) \in [4, \infty)^6$ certifying the stationary 5-step coboundary inequality (`585,874` total boxes visited: `294,985` certified terminal leaves = `187,958` points + `107,027` infinite rays, and `290,889` internal splits from `4,096` initial orthant roots; `0` violations, minimum positive gap `1193/17500`, plus poisoned negative control `b0 += 5000` strictly rejected; see [`verification/VERIFICATION_RECEIPT_ERDOS65_WAVE3.json`](verification/VERIFICATION_RECEIPT_ERDOS65_WAVE3.json)).
   - Finite dynamic-programming table checks for `light()` (`10,927` DP states) and Row A (`4,695` DP states), plus vertex-level DFS cycle enumeration on $C_{52} + \{(0, 21), (30, 51)\}$, also run in `verify_erdos65_wave3.py` (while Lean `erdos65_light_and_bootstrap` certifies the resulting rational evaluations and bootstrap).
   - The graph-theoretic reduction from minimal counterexamples of Erdős #65(ii) to the stationary 5-step coboundary inequality is external mathematical prose / Python-audited, NOT formalized from graph definitions inside Lean.

## Reproducibility

```bash
python3 verify_erdos65_wave3.py
cd erdos65_wave3_lean436 && lake build
```
