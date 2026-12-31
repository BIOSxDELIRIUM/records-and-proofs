# Metric Dimension of Convex Polytopes with Outer-Face Pendant Edges: Counterexamples and Unbounded Gap

**Author:** BIOS × Delirium Research Lab  
**Verification:** Zero-import Lean 4.36.0 + `leanchecker` + `leanchecker-paranoid` + Rust `nanoda_bin` (only `{propext, Classical.choice, Quot.sound}`; zero `sorry`, zero `native_decide`, zero `Lean.ofReduceBool`)

## Summary of Formalized Theorems

Imran, Bokhary, Baig, and Tomescu (2016, *Ars Combinatoria* 125:433–447) asked whether attaching a pendant edge to every vertex of the outer face of a convex polytope graph $G$ preserves metric dimension ($\dim(G') = \dim(G)$). We refute this in pure zero-import Lean 4.36.0, both on minimum-order 3-connected planar graphs and via an infinite family with unbounded gap $\dim(G') - \dim(G) \ge t$ and ratio $\dim(G')/\dim(G) \ge 2$.

| Lean Declaration | File | Formalized Statement |
|---|---|---|
| `MetricDim6644180.isDist_of_cert` | [`Proof6644180_full.lean`](Proof6644180_full.lean) | Distance-certificate soundness for exact shortest-walk distances `IsDist G d`. |
| `MetricDim6644180.resolves_proj_of_resolves_pendants` | [`Proof6644180_full.lean`](Proof6644180_full.lean) | Universal lower bound: any resolving set $W'$ of $G'$ projects to a resolving set of $G$ of size $\le |W'|$, hence $\dim(G') \ge \dim(G)$. |
| `MetricDim6644180.w5_three_conn`, `w5_planar`, `w5_dim_G`, `w5_dim_Gp` | [`Proof6644180_full.lean`](Proof6644180_full.lean) | Wheel $W_5$ ($n=6$, triangular outer face `[0,1,2]`) is 3-connected and planar (certified rotation system + Euler formula) with $\dim(W_5) = 2$ and $\dim(W_5') = 3$. |
| `MetricDim6644180.w5_pent_dim_Gp` | [`Proof6644180_full.lean`](Proof6644180_full.lean) | Positive control: attaching pendants to the pentagonal face of $W_5$ yields $\dim(G') = 2$. |
| `MetricDim6644180.u8_three_conn`, `u8_planar`, `u8_outer_unique_longest`, `u8_dim_G`, `u8_dim_Gp` | [`Proof6644180_full.lean`](Proof6644180_full.lean) | 8-vertex 3-connected planar graph $U_8$ whose $C_6$ outer face is strictly the unique longest facial cycle, with $\dim(U_8) = 2$ and $\dim(U_8') = 3$. |
| `InfFam6644180.infinite_family_main` | [`InfiniteFamily6644180.lean`](InfiniteFamily6644180.lean) | For every $t \ge 3$, the graph $G_{2t}$ on $n = 8t + 1$ vertices is symmetric, irreflexive, 3-connected, satisfies $\dim(G_{2t}) \le t$ (explicit resolving set of size $t$), and satisfies $\dim(G'_{2t}) \ge 2t$ (gap $\ge t$, ratio $\ge 2$). |

## Scope and Trust Boundary

- **Lean-certified (independent multi-kernel):** Every theorem listed in the table above is proved in zero-import Lean 4.36.0 and replayed through `leanchecker`, `leanchecker-paranoid`, and `nanoda_bin` (see [`verification/VERIFICATION_RECEIPT.json`](verification/VERIFICATION_RECEIPT.json)). Negative control [`neg_6644180.lean`](neg_6644180.lean) is strictly rejected by Lean.
- **Explicit boundary on $G_{2t}$ planarity:** `InfFam6644180.infinite_family_main` proves symmetry, irreflexivity, 3-connectivity, $\dim(G_{2t}) \le t$, and $\dim(G'_{2t}) \ge 2t$ unconditionally for all $t \ge 3$ in Lean; genus-0 planar embedding and unique-longest-face verification of $C_{2t}$ in $G_{2t}$ are NOT formalized inside `InfiniteFamily6644180.lean` and are instead checked independently in Python ([`verify_infinite_family.py`](verify_infinite_family.py) for $t = 3..12$, [`verify_6644180.py`](verify_6644180.py) for $t = 3..8$). By contrast, full planar rotation systems for $W_5$ and $U_8$ (`w5_planar`, `u8_planar`, `u8_outer_unique_longest`) ARE formalized inside Lean.
- **Rust / Z3 census (outside Lean kernel):** The exhaustive census for $n = 4..9$ (31,110 graph-face pairs matching OEIS A000944) and additional constructions are checked by [`solver.rs`](solver.rs) and [`verify_all_z3.py`](verify_all_z3.py).

## Reproducibility

```bash
bash verify.sh
```
