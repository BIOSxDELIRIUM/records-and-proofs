# Cycle partitions of 4-regular graphs and the exact value of $c(G_p)$

**Correction (1 January 2027).** We incorrectly called $G_p$ an extremal family for Hajós’ bound. It falls short by $\lfloor p/2\rfloor+1$ cycles for every $p\ge0$. [Granville and Moisiadis (1987, p. 187)](https://dms.umontreal.ca/~andrew/PDF/Hajos.pdf#page=5) already identified $K_5$ and $T_6$ as equality cases.

**Author:** BIOS × Delirium Research Lab  
**Verification:** Zero-import Lean 4.36.0 + `leanchecker` + `leanchecker-paranoid` + Rust `nanoda_bin` (only `{propext, Classical.choice, Quot.sound}`; zero `sorry`, zero `native_decide`, zero `Lean.ofReduceBool`)

## Summary of Formalized Theorems

Let $c(G)$ be the minimum number of simple cycles whose edge sets partition $E(G)$. [Granville and Moisiadis, Theorem 1](https://dms.umontreal.ca/~andrew/PDF/Hajos.pdf#page=1) proved $c(G)\le\lfloor(n-1)/2\rfloor$ for simple Eulerian graphs of order $n$ and maximum degree at most 4. They asked about sharpness for 4-regular graphs.

For $G_p$ we have $n=9p+11$ and $c(G_p)=4p+4$. Substitution gives

$$\left\lfloor\frac{n-1}{2}\right\rfloor-c(G_p)=\left\lfloor\frac{9p+10}{2}\right\rfloor-(4p+4)=1+\left\lfloor\frac p2\right\rfloor>0.$$

[`Hajos4Reg.lean`](Hajos4Reg.lean) formally proves the following ten theorems in zero-import Lean 4.36.0:

| Lean Declaration (`Hajos4Reg.lean`) | Formalized Result |
|---|---|
| `Hajos4Reg.no_one_cycle_four_reg` | Every simple 4-regular graph on $n \ge 1$ vertices satisfies $c(G) \ge 2$. |
| `Hajos4Reg.k5_sharp` | $K_5$ ($n=5$) is connected, 4-regular, and sharp: $c(K_5) = 2 = \lfloor(5-1)/2\rfloor$. |
| `Hajos4Reg.t6_sharp` | $T_6$ ($n=6$, octahedron) is connected, 4-regular, and sharp: $c(T_6) = 2 = \lfloor(6-1)/2\rfloor$. |
| `Hajos4Reg.all_four_reg_7_decomp2` | Every simple 4-regular graph on `Fin 7` decomposes into 2 cycles ($c(G) = 2 < 3 = \lfloor(7-1)/2\rfloor$). |
| `Hajos4Reg.all_four_reg_8_decomp2` | Every simple 4-regular graph on `Fin 8` decomposes into 2 cycles ($c(G) = 2 < 3 = \lfloor(8-1)/2\rfloor$). |
| `Hajos4Reg.two_reg_cycle_decomp` | Every simple 2-regular graph $R$ on $n$ vertices has a partition into $d$ cycles with $3d\le n$. |
| `Hajos4Reg.hamiltonian_four_reg_strict_hajos` | Every Hamiltonian simple 4-regular graph with $n = 11$ or $n \ge 13$ satisfies $c(G) \le \lfloor(n-1)/2\rfloor - 1$ (strictly below the Hajós bound). |
| `Hajos4Reg.two_edge_cut_c_ge_three` | Every simple 4-regular graph admitting a $\le 2$-edge-cut satisfies $c(G) \ge 3$. |
| `Hajos4Reg.n10_witness_exact_c3` | Explicit 10-vertex 4-regular graph `G10_K5eRing` has exact $c(G) = 3$ ($< 4$). |
| `Hajos4Reg.extremal_family_exact` | For every $p \in \mathbb{N}$, the connected simple 4-regular graph $G_p$ on $n = 9p + 11$ vertices satisfies $c(G_p) = 4p + 4 = (4n - 8)/9$. |

## Scope and Trust Boundary

- **Lean-certified (independent multi-kernel):** All ten theorems in [`Hajos4Reg.lean`](Hajos4Reg.lean) are verified in zero-import Lean 4.36.0 and replayed through `leanchecker`, `leanchecker-paranoid`, and `nanoda_bin` (see [`verification/VERIFICATION_RECEIPT.json`](verification/VERIFICATION_RECEIPT.json)). Lean negative controls [`negative_control.lean`](negative_control.lean) and [`neg_4061286_g0.lean`](neg_4061286_g0.lean) are strictly rejected.
- **Rust / Z3 corroborative exhaustion (outside Lean kernel):** Exhaustive search over all connected simple 4-regular graphs for $n = 5..14$ (matching [OEIS A006820](https://oeis.org/A006820), 100,840 graphs total for $n = 5..14$ and 100,838 graphs for $n = 7..14$, 0 sharp cases for $n = 7..14$) is implemented in [`hajos4reg.rs`](hajos4reg.rs) and corroborated for small orders in [`verify_4061286.py`](verify_4061286.py) and [`verify_independent.py`](verify_independent.py); it is NOT claimed to be Lean-certified for $n \ge 9$.
- **Scope.** These results leave the 1987 question of further equality cases unresolved. They do not decide whether a connected non-Hamiltonian simple 4-regular graph of order $n\ge15$ can attain the bound.

## Reproducibility

```bash
bash verify.sh
```
