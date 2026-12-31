# Refutation of Hypermatching Ramsey Witness Uniqueness Across the Four Smallest Cases

**Author:** BIOS × Delirium Research Lab  
**Verification:** Zero-import Lean 4.36.0 + `leanchecker` + `leanchecker-paranoid` + Rust `nanoda_bin` (only `{propext, Classical.choice, Quot.sound}`; zero `sorry`, zero `native_decide`, zero `Lean.ofReduceBool`)

## Summary of Formalized Theorems

This package investigates uniqueness of $r$-uniform hypergraph witnesses on $N = (r+1)n - 1$ vertices with clique number $< \ell$ that arrow the $n$-edge matching $n K_r^r$ in both 2-colorings (`Arrows2_*`) and $\mathbb{Z}_n$-zero-sum colorings (`ArrowsZ*`), addressing the uniqueness question posed in the hypermatching Ramsey setting (Baginski, 2005).

In [`Baginski2225453.lean`](Baginski2225453.lean), pairs of non-isomorphic valid witnesses are certified directly in the Lean 4.36.0 kernel across all four smallest parameter tuples $(n, r, \ell) \in \{(2,2,4), (2,2,5), (3,2,4), (2,3,5)\}$, alongside matching lower bounds on $(r+1)n - 2$ vertices:

| Lean Declaration (`Baginski2225453.lean`) | Parameter Tuple $(n,r,\ell)$, $N$ | Certified Statement |
|---|---|---|
| `Baginski2225453.case_2_2_4_disproof` | $(2,2,4)$, $N=5$ | $C_5$ (5 edges) and $K_{2,2,1}$ (8 edges, $K_4$-saturated) are both $K_4$-free, arrow $(2K_2)_2$ and $(2K_2)_{\mathbb{Z}_2}$, and are non-isomorphic. |
| `Baginski2225453.case_2_2_5_disproof` | $(2,2,5)$, $N=5$ | $C_5$ (5 edges) and $K_5 - e$ (9 edges, $K_5$-saturated) are both $K_5$-free, arrow $(2K_2)_2$ and $(2K_2)_{\mathbb{Z}_2}$, and are non-isomorphic. |
| `Baginski2225453.case_3_2_4_saturated_disproof` | $(3,2,4)$, $N=8$ | $T(8,3) = K_{3,3,2}$ (21 edges) and $C_5 + \overline{K_3}$ (20 edges) are both $K_4$-free, $K_4$-saturated, arrow $(3K_2)_{\mathbb{Z}_3}$ and $(3K_2)_2$, and are non-isomorphic. |
| `Baginski2225453.case_3_2_4_min12_disproof` | $(3,2,4)$, $N=8$ | Two 12-edge graphs (`G_min12A` and triangle-free `G_min12B`) are $K_4$-free, arrow $(3K_2)_{\mathbb{Z}_3}$ and $(3K_2)_2$, and are non-isomorphic. |
| `Baginski2225453.case_2_3_5_extremal_disproof` | $(2,3,5)$, $N=7$ | Two 30-edge $K_5^3$-free, $K_5^3$-saturated 3-graphs (`H_235_1` and `H_235_4`, matching $\mathrm{ex}(7, K_5^3) = 30$) arrow $(2K_3^3)_2$ and $(2K_3^3)_{\mathbb{Z}_2}$ and are non-isomorphic. |
| `Baginski2225453.lower_bound_K4_not_arrows` | $N = 4$ | $K_4$ does not arrow $(2K_2)_2$ or $(2K_2)_{\mathbb{Z}_2}$. |
| `Baginski2225453.lower_bound_K7_not_arrows` | $N = 7$ | $K_7$ does not arrow $(3K_2)_2$ or $(3K_2)_{\mathbb{Z}_3}$. |
| `Baginski2225453.lower_bound_K6_3_not_arrows` | $N = 6$ | $K_6^3$ does not arrow $(2K_3^3)_2$ or $(2K_3^3)_{\mathbb{Z}_2}$. |

## Scope and Trust Boundary

- **Lean-certified (independent dual/triple kernel):** All explicit non-isomorphic witness pairs above, lower bounds, and Lean negative controls (`neg_control_K44_not_arrows`, `neg_control_K73_minus_K53_not_arrows`, plus rejected [`neg_2225453.lean`](neg_2225453.lean)) are verified in zero-import Lean 4.36.0 and replayed via `leanchecker`, `leanchecker-paranoid`, and `nanoda_bin` (see [`verification/VERIFICATION_RECEIPT.json`](verification/VERIFICATION_RECEIPT.json)).
- **C/Python exhaustive census (outside Lean kernel):** Exhaustive graph counts (e.g., 6,431 $K_4$-free 8-vertex graphs, 535 witnesses, 13 saturated / 7 witnesses, and the 4 non-isomorphic 30-edge $K_5^3$-free 7-vertex 3-graphs) are checked by [`verify_cegar_fast.c`](verify_cegar_fast.c) and [`verify_2225453.py`](verify_2225453.py), not formalized inside Lean.

## Reproducibility

```bash
bash verify.sh
```
