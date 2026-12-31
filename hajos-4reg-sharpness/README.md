# Sharpness of Hajós' Conjecture for Simple 4-Regular Graphs and Infinite Extremal Family $G_p$

**Author:** BIOS × Delirium Research Lab  
**Verification:** Zero-import Lean 4.36.0 + `leanchecker` + `leanchecker-paranoid` + Rust `nanoda_bin` (only `{propext, Classical.choice, Quot.sound}`; zero `sorry`, zero `native_decide`, zero `Lean.ofReduceBool`)

## Summary of Formalized Theorems

For an even graph $G$ on $n$ vertices, let $c(G)$ denote the minimum number of edge-disjoint simple cycles partitioning $E(G)$. Hajós' conjecture asks whether $c(G) \le \lfloor(n-1)/2\rfloor$ for every simple even graph; Granville and Moisiadis (1987, *Congr. Numer.* 56:183–187) established the bound for all graphs of maximum degree 4.

[`Hajos4Reg.lean`](Hajos4Reg.lean) formally proves the following ten theorems in zero-import Lean 4.36.0:

| Lean Declaration (`Hajos4Reg.lean`) | Formalized Result |
|---|---|
| `Hajos4Reg.no_one_cycle_four_reg` | Every simple 4-regular graph on $n \ge 1$ vertices satisfies $c(G) \ge 2$. |
| `Hajos4Reg.k5_sharp` | $K_5$ ($n=5$) is connected, 4-regular, and sharp: $c(K_5) = 2 = \lfloor(5-1)/2\rfloor$. |
| `Hajos4Reg.t6_sharp` | $T_6$ ($n=6$, octahedron) is connected, 4-regular, and sharp: $c(T_6) = 2 = \lfloor(6-1)/2\rfloor$. |
| `Hajos4Reg.all_four_reg_7_decomp2` | Every simple 4-regular graph on `Fin 7` decomposes into 2 cycles ($c(G) = 2 < 3 = \lfloor(7-1)/2\rfloor$). |
| `Hajos4Reg.all_four_reg_8_decomp2` | Every simple 4-regular graph on `Fin 8` decomposes into 2 cycles ($c(G) = 2 < 3 = \lfloor(8-1)/2\rfloor$). |
| `Hajos4Reg.two_reg_cycle_decomp` | Every simple 2-regular graph $R$ on $n$ vertices decomposes into $D$ cycles with $3|D| \le n$. |
| `Hajos4Reg.hamiltonian_four_reg_strict_hajos` | Every Hamiltonian simple 4-regular graph with $n = 11$ or $n \ge 13$ satisfies $c(G) \le \lfloor(n-1)/2\rfloor - 1$ (strictly below the Hajós bound). |
| `Hajos4Reg.two_edge_cut_c_ge_three` | Every simple 4-regular graph admitting a $\le 2$-edge-cut satisfies $c(G) \ge 3$. |
| `Hajos4Reg.n10_witness_exact_c3` | Explicit 10-vertex 4-regular graph `G10_K5eRing` has exact $c(G) = 3$ ($< 4$). |
| `Hajos4Reg.extremal_family_exact` | For every $p \in \mathbb{N}$, the connected simple 4-regular graph $G_p$ on $n = 9p + 11$ vertices satisfies exact $c(G_p) = 4p + 4 = (4n - 8)/9$. |

## Scope and Trust Boundary

- **Lean-certified (independent multi-kernel):** All ten theorems in [`Hajos4Reg.lean`](Hajos4Reg.lean) are verified in zero-import Lean 4.36.0 and replayed through `leanchecker`, `leanchecker-paranoid`, and `nanoda_bin` (see [`verification/VERIFICATION_RECEIPT.json`](verification/VERIFICATION_RECEIPT.json)). Lean negative controls [`negative_control.lean`](negative_control.lean) and [`neg_4061286_g0.lean`](neg_4061286_g0.lean) are strictly rejected.
- **Rust / Z3 corroborative exhaustion (outside Lean kernel):** Exhaustive search over all connected simple 4-regular graphs for $n = 5..14$ (matching [OEIS A006820](https://oeis.org/A006820), 100,840 graphs total for $n = 5..14$ and 100,838 graphs for $n = 7..14$, 0 sharp cases for $n = 7..14$) is implemented in [`hajos4reg.rs`](hajos4reg.rs) and corroborated for small orders in [`verify_4061286.py`](verify_4061286.py) and [`verify_independent.py`](verify_independent.py); it is NOT claimed to be Lean-certified for $n \ge 9$.
- **Open boundary:** Unconditional non-sharpness for arbitrary non-Hamiltonian simple 4-regular graphs of order $n \ge 15$ remains open and is not claimed.

## Reproducibility

```bash
bash verify.sh
```
