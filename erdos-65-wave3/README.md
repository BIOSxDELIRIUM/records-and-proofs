# Erdős Problem #65(ii), smaller side 3: certified arithmetic for order bounds at girth at least 12, and $D = 9$ sharpness

**Author:** BIOS × Delirium Research Lab  
**Problem status on [erdosproblems.com/65](https://www.erdosproblems.com/65) (as of 2026-12-31): open.** Let $s(G) = \sum_{L} 1/L$ be the sum over the distinct cycle lengths $L$ of $G$. Part (ii) asks whether, among the graphs with $n$ vertices and $kn$ edges, $s(G)$ is smallest for a complete bipartite graph. For smaller side $a$ this reads: do $n \ge 2a$ and $e(G) \ge a(n-a)$ imply $s(G) \ge s(K_{a,n-a}) = \frac14 + \frac16 + \dots + \frac1{2a}$? This package concerns only $a = 3$, that is, $e(G) \ge 3n - 9$ and $s(G) \ge 5/12$. The inequality is not strict: $K_{3,n-3}$ has exactly $3n - 9$ edges and its cycle lengths are 4 and 6, so its sum is exactly $\frac14 + \frac16 = \frac5{12}$. Problem #65 is NOT solved here, not even for $a = 3$.

**Verification:** Zero-Mathlib Lean 4.36.0 + `leanchecker` + `leanchecker-paranoid` + Rust `nanoda_bin` (`3,030` declarations checked / `215,006` export lines, `0` errors, only `{propext, Classical.choice, Quot.sound}`; zero `sorry`, zero `native_decide`, zero `Lean.ofReduceBool`) + exact Python `Fraction` infinite-orthant partition audit ([`verify_erdos65_wave3.py`](verify_erdos65_wave3.py), zero floats in checks).

## Honest Statement of What Is Proved (and Relation to Related Public Work)

- **What is machine-checked here:** the rational arithmetic, the monotonicity statements and the finite case checks listed in the next section, and the cycle structure of the $D = 9$ examples.
- **What these checks are for:** lower bounds on the order $n$ of a minimal counterexample $G$ with **girth at least 12**, $e \ge 3n - 9$ and $s(G) \le 5/12$:
  - **General order bound:** $n \ge 82,805$ (`T_H(82800, 209) = 36269402681488831 / 438012000000 > 82804`, and Row-A handles $\Delta \ge 300$);
  - **Nonbipartite order bound:** $n \ge 82,824$ (via all 171 `(s, length)` cases of the `outside` argument + irregular Moore checks at $s \in \{16, 17, 18\}$);
  - **Nonbipartite 4-core order bound:** $|V(\text{4-core})| \ge 84,068$ (via `odd` girth analysis for $g \in \{25, 27, 29, 31, 33\}$ and $g \ge 35$).
- **What is missing for these bounds:** the argument that leads from a graph to these inequalities is **not in this repository**. The comments in the code refer to it as `GAP.md`, `certificate.py`, `outside.py` and `odd.py`. Until it is published, a reader can check the numbers but not the three order bounds, which should be read as conditional on that argument.
- **What is NOT covered:** girth below 12. Nothing here excludes a minimal counterexample of girth 11 or less, so 82,805 is not a lower bound for every minimal counterexample. According to D. Seijo (below), a least counterexample for $a = 3$ has girth 8, 10 or 12. If that is right, the bounds above concern girth exactly 12, and girths 8 and 10 stay untouched.
- **Exact sharpness of the chord-cover cycle-length bound at $D = 9$:** universal family for $M \ge 13$ and explicit graph $C_{52} + \{(0, 21), (30, 51)\}$ (54 edges, 6 total simple cycles of lengths `{12, 22, 22, 32, 32, 52}`, every edge covered by a cycle of length $\le 22$).

### Related work

No priority is claimed. Works on part (ii) known to us on 1 January 2027:

- R. Montgomery, A. Milojević, A. Pokrovskiy, B. Sudakov, [arXiv:2609.26401](https://arxiv.org/abs/2609.26401) (22 September 2026): part (ii) for all sufficiently large $a$; no explicit threshold, so $a = 3$ is not covered.
- V. Psykovsky, [doi:10.5281/zenodo.25189121](https://doi.org/10.5281/zenodo.25189121) (14 December 2026): $a = 2$ for every $n$, computer-assisted. For $a = 3$, as quoted by Seijo: a least counterexample has girth at least 7, and girth at least 17 is impossible.
- F. Moreno Ruiz, [erdos-65-harmonic-cycle-lengths-4k](https://github.com/f3rnandomoreno/erdos-65-harmonic-cycle-lengths-4k) (22 December 2026): all $a \ge 2$ with $2a \le n \le 4a + 1$.
- jartox11, [submission xy4hdv](https://erdosproblemaday.com/submission/xy4hdv) (23 December 2026): $a = 3$ for $6 \le n \le 55$, and order bounds by girth for a minimal exception, without a condition on the girth.
- J. Lopez, [erdos-65-cycle-gap](https://github.com/Javilop/erdos-65-cycle-gap) (24 December 2026): uniqueness and a gap for $a = 2$.
- D. Seijo, [palmentropyc/erdos-65](https://github.com/palmentropyc/erdos-65) (28 December 2026), computer-assisted: for $a = 3$ a graph with at least $3n - 9$ edges and no cycle of length 3, 4, 6, 8, 10 or 12 has $s(G) > 5/12$; in particular girth at least 13 is excluded. With Psykovsky's theorem, a least counterexample has girth 8, 10 or 12.
- N. F. Martini, [rolottr/erdos-65-reciprocal-cycle-lengths](https://github.com/rolottr/erdos-65-reciprocal-cycle-lengths) (30 December 2026), in Lean: $a = 3$ when every cycle has length at most 34.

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
   - The graph-theoretic reduction from minimal counterexamples of Erdős #65(ii) to the stationary 5-step coboundary inequality is NOT formalized in Lean and is NOT included in this repository.

## Reproducibility

```bash
python3 verify_erdos65_wave3.py
cd erdos65_wave3_lean436 && lake build
```
