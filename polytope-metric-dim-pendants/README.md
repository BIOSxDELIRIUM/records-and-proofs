# Metric dimension of polytope graphs with leaves on the outer face

**Correction (1 January 2027).** We overlooked [JunHong Ong’s earlier construction (22 December 2026)](https://github.com/junhong128/imran-bokhary-baig-metric-dimension-conjecture-counterexample/blob/28903b0ec29e23a48765377e3240b02b77964844/derivation.md). For even $n\ge8$ his graphs have dimension $3$ before the leaves are added and $\lceil n/3\rceil$ afterwards. The unbounded gap was already known.

**Author:** BIOS × Delirium Research Lab  
**Verification:** Zero-import Lean 4.36.0 + `leanchecker` + `leanchecker-paranoid` + Rust `nanoda_bin` (only `{propext, Classical.choice, Quot.sound}`; zero `sorry`, zero `native_decide`, zero `Lean.ofReduceBool`)

## Summary of Formalized Theorems

[Imran, Bokhary, Baig and Tomescu (2016, p. 446)](https://combinatorialpress.com/article/ars/Volume%20125/volume-125-paper-37.pdf#page=14) asked whether $\dim(G')=\dim(G)$ always holds when a leaf is attached to each vertex on the outer cycle of a plane drawing of a convex polytope graph $G$. Ong addressed [a related 2013 conjecture about families of constant dimension](https://doi.org/10.1080/09728600.2013.12088746). His family also answers the 2016 question in the negative.

Here the choice of outer face matters. On the wheel $W_5$, adding leaves raises the dimension from 2 to 3 for a triangular outer face and leaves it at 2 for the pentagonal face. On $U_8$, the dimension rises from 2 to 3 even when the outer face is the unique longest face.

| Lean Declaration | File | Formalized Statement |
|---|---|---|
| `MetricDim6644180.isDist_of_cert` | [`Proof6644180_full.lean`](Proof6644180_full.lean) | Distance-certificate soundness for exact shortest-walk distances `IsDist G d`. |
| `MetricDim6644180.resolves_proj_of_resolves_pendants` | [`Proof6644180_full.lean`](Proof6644180_full.lean) | Universal lower bound: any resolving set $W'$ of $G'$ projects to a resolving set of $G$ of size $\le |W'|$, hence $\dim(G') \ge \dim(G)$. |
| `MetricDim6644180.w5_three_conn`, `w5_planar`, `w5_dim_G`, `w5_dim_Gp` | [`Proof6644180_full.lean`](Proof6644180_full.lean) | Wheel $W_5$ ($n=6$, triangular outer face `[0,1,2]`) is 3-connected and planar (certified rotation system + Euler formula) with $\dim(W_5) = 2$ and $\dim(W_5') = 3$. |
| `MetricDim6644180.w5_pent_dim_Gp` | [`Proof6644180_full.lean`](Proof6644180_full.lean) | Positive control: attaching pendants to the pentagonal face of $W_5$ yields $\dim(G') = 2$. |
| `MetricDim6644180.u8_three_conn`, `u8_planar`, `u8_outer_unique_longest`, `u8_dim_G`, `u8_dim_Gp` | [`Proof6644180_full.lean`](Proof6644180_full.lean) | 8-vertex 3-connected planar graph $U_8$ whose $C_6$ outer face is strictly the unique longest facial cycle, with $\dim(U_8) = 2$ and $\dim(U_8') = 3$. |
| `InfFam6644180.infinite_family_main` | [`InfiniteFamily6644180.lean`](InfiniteFamily6644180.lean) | For $t\ge3$ and a shortest-path distance function on $G_{2t}$ (`IsDistV dist`), Lean proves symmetry, irreflexivity, 3-connectivity and the bounds $\dim(G_{2t})\le t$ and $\dim(G'_{2t})\ge2t$ using `pendDistVP` for the augmented distances. The gap is at least $t$ and the ratio at least 2. |

## Scope and Trust Boundary

- **Lean-certified (independent multi-kernel):** Every theorem listed in the table above is proved in zero-import Lean 4.36.0 and replayed through `leanchecker`, `leanchecker-paranoid`, and `nanoda_bin` (see [`verification/VERIFICATION_RECEIPT.json`](verification/VERIFICATION_RECEIPT.json)). Negative control [`neg_6644180.lean`](neg_6644180.lean) is strictly rejected by Lean.
- **Planarity.** The Lean proofs include planar rotation systems for $W_5$ and $U_8$. For $G_{2t}$ the embedding argument is outside Lean. Start with a wheel with rim $r_0,\ldots,r_{2t-1}$ and hub $h$. In each sector insert $c_i$ in $(h,r_i,r_{i+1})$, then $d_i$ in $(c_i,r_i,r_{i+1})$, then $x_i$ in $(d_i,c_i,r_{i+1})$, joining each new vertex to the three corners of its face. Indices wrap around the rim. This gives the edges of `famAdj` and leaves the outer $2t$-gon as the only nontriangular face. [`verify_infinite_family.py`](verify_infinite_family.py) checks $3\le t\le12$ and [`verify_6644180.py`](verify_6644180.py) checks $3\le t\le8$.
- **Rust / Z3 census (outside Lean kernel):** The exhaustive census for $n = 4..9$ (31,110 graph-face pairs matching OEIS A000944) and additional constructions are checked by [`solver.rs`](solver.rs) and [`verify_all_z3.py`](verify_all_z3.py).

## Reproducibility

```bash
bash verify.sh
```
