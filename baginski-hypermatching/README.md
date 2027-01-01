# Non-isomorphic witnesses for small hypermatchings

**Correction (1 January 2027).** Our title misrepresented [Baginski’s question (p. 8)](https://faculty.fairfield.edu/pbaginski/Papers/Idaho.pdf#page=8) as a uniqueness claim. He asks for a count. Nonuniqueness in both five-vertex cases already follows from [Burr, Erdős and Lovász (1976), Theorem 10](https://www.renyi.hu/~p_erdos/1976-23.pdf#page=21).

**Author:** BIOS × Delirium Research Lab  
**Verification:** Zero-import Lean 4.36.0 + `leanchecker` + `leanchecker-paranoid` + Rust `nanoda_bin` (only `{propext, Classical.choice, Quot.sound}`; zero `sorry`, zero `native_decide`, zero `Lean.ofReduceBool`)

## Summary of Formalized Theorems

Baginski asks how many non-isomorphic $r$-uniform hypergraphs on $N=(r+1)n-1$ vertices have clique number at most $r+1$ and have the following property. Every $\mathbb{Z}_n$-colouring of the edges contains a matching of $n$ edges whose colours sum to zero. We use clique number $<\ell$, so his condition is $\ell=r+2$. The row $(2,2,5)$ relaxes it. We also check the two-colour monochromatic matching property.

Theorem 10 says that every two-colouring of a graph yields two disjoint edges of the same colour exactly when the graph contains $C_5$ or three disjoint edges. On five vertices three disjoint edges are impossible, so the criterion reduces to containing $C_5$. Both $K_{2,2,1}$ and $K_5-e$ contain it, and for two edges equal colours are equivalent to zero sum modulo 2. This argument covers only the two rows with $n=r=2$.

[`Baginski2225453.lean`](Baginski2225453.lean) certifies explicit pairs of non-isomorphic witnesses for four choices of $(n,r,\ell)$ and lower bounds on the number of vertices. These pairs alone do not give a complete count.

| Lean Declaration (`Baginski2225453.lean`) | Parameter Tuple $(n,r,\ell)$, $N$ | Certified Statement |
|---|---|---|
| `Baginski2225453.case_2_2_4_disproof` | $(2,2,4)$, $N=5$ | $C_5$ (5 edges) and $K_{2,2,1}$ (8 edges, $K_4$-saturated) are both $K_4$-free, arrow $(2K_2)_2$ and $(2K_2)_{\mathbb{Z}_2}$, and are non-isomorphic. |
| `Baginski2225453.case_2_2_5_disproof` | $(2,2,5)$, $N=5$ | $C_5$ (5 edges) and $K_5 - e$ (9 edges, $K_5$-saturated) are both $K_5$-free, arrow $(2K_2)_2$ and $(2K_2)_{\mathbb{Z}_2}$, and are non-isomorphic. |
| `Baginski2225453.case_3_2_4_saturated_disproof` | $(3,2,4)$, $N=8$ | $T(8,3) = K_{3,3,2}$ (21 edges) and $C_5 + \overline{K_3}$ (20 edges) are both $K_4$-free, $K_4$-saturated, arrow $(3K_2)_{\mathbb{Z}_3}$ and $(3K_2)_2$, and are non-isomorphic. |
| `Baginski2225453.case_3_2_4_min12_disproof` | $(3,2,4)$, $N=8$ | Two 12-edge graphs (`G_min12A` and triangle-free `G_min12B`) are $K_4$-free, arrow $(3K_2)_{\mathbb{Z}_3}$ and $(3K_2)_2$, and are non-isomorphic. |
| `Baginski2225453.case_2_3_5_extremal_disproof` | $(2,3,5)$, $N=7$ | Two 30-edge $K_5^3$-free, $K_5^3$-saturated 3-graphs (`H_235_1` and `H_235_4`) arrow $(2K_3^3)_2$ and $(2K_3^3)_{\mathbb{Z}_2}$ and are non-isomorphic. |
| `Baginski2225453.lower_bound_K4_not_arrows` | $N = 4$ | $K_4$ does not arrow $(2K_2)_2$ or $(2K_2)_{\mathbb{Z}_2}$. |
| `Baginski2225453.lower_bound_K7_not_arrows` | $N = 7$ | $K_7$ does not arrow $(3K_2)_2$ or $(3K_2)_{\mathbb{Z}_3}$. |
| `Baginski2225453.lower_bound_K6_3_not_arrows` | $N = 6$ | $K_6^3$ does not arrow $(2K_3^3)_2$ or $(2K_3^3)_{\mathbb{Z}_2}$. |

## Scope and Trust Boundary

- **Lean-certified (independent dual/triple kernel):** All explicit non-isomorphic witness pairs above, lower bounds, and Lean negative controls (`neg_control_K44_not_arrows`, `neg_control_K73_minus_K53_not_arrows`, plus rejected [`neg_2225453.lean`](neg_2225453.lean)) are verified in zero-import Lean 4.36.0 and replayed via `leanchecker`, `leanchecker-paranoid`, and `nanoda_bin` (see [`verification/VERIFICATION_RECEIPT.json`](verification/VERIFICATION_RECEIPT.json)).
- **Enumeration outside Lean.** Among 6,431 non-isomorphic $K_4$-free graphs on eight vertices, [`verify_cegar_fast.c`](verify_cegar_fast.c) reports 535 witnesses, including 7 of the 13 saturated graphs. On seven vertices [`verify_2225453.py`](verify_2225453.py) finds four non-isomorphic $K_5^3$-free 3-graphs with 30 edges. The Lean theorem for the 30-edge pair certifies saturation and the witness properties. It does not establish the maximum edge count or the completeness of the enumeration.

## Reproducibility

```bash
bash verify.sh
```
