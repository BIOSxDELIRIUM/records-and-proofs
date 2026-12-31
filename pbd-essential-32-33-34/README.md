# PBD Essentiality of 32, 33, and 34 in $N_5^\infty$

**Author:** BIOS × Delirium Research Lab  
**Verification:** Zero-import Lean 4.36.0 + `leanchecker` + `leanchecker-paranoid` + Rust `nanoda_bin` (only `{propext, Classical.choice, Quot.sound}`; zero `sorry`, zero `native_decide`, zero `Lean.ofReduceBool`)

## Summary of Formalized Theorems

Let $N_5^\infty = \{1\} \cup \{v \in \mathbb{N} : v \ge 5\}$. In [`PbdEssential323334.lean`](PbdEssential323334.lean), a nontrivial pairwise balanced design on $v$ points with block sizes in $\{5, \dots, v-1\}$ is defined as `PbdEssential323334.NontrivialPBD5 v`: a list of duplicate-free blocks of `Fin v`, each of length $5 \le |B| < v$, such that every pair of distinct points $x \neq y \in \mathrm{Fin}\,v$ lies in a unique block index.

All five headline theorems are unconditionally kernel-proved with zero external imports:

| Lean Declaration (`PbdEssential323334.lean`) | Formal Statement | Summary |
|---|---|---|
| `PbdEssential323334.pbd_31_exists` | `Nonempty (NontrivialPBD5 31)` | Non-vacuity control via the $\mathrm{PG}(2,5)$ Singer difference set $\{0, 1, 3, 8, 12, 18\} \pmod{31}$ (31 blocks of size 6). |
| `PbdEssential323334.no_pbd_32` | `NontrivialPBD5 32 -> False` | Unique block-size profile $(B_5=25, B_6=15, B_7=1)$; exhaustive kernel refutation across all 56 reduced $5 \times 5$ Latin squares. |
| `PbdEssential323334.no_pbd_33` | `NontrivialPBD5 33 -> False` | Unique profile $(B_5=36, B_6=0, B_7=8)$; $K_8 \to K_5$ Petersen 6-valid-functions collision refutation. |
| `PbdEssential323334.no_pbd_34` | `NontrivialPBD5 34 -> False` | Unique profile $(B_5=21, B_6=22, B_7=1)$ yields $42 > 21$, contradiction. |
| `PbdEssential323334.essential_32_33_34_in_N5` | `(NontrivialPBD5 32 -> False) /\ (NontrivialPBD5 33 -> False) /\ (NontrivialPBD5 34 -> False)` | Conjunction establishing that 32, 33, and 34 are essential in $N_5^\infty$. |

## Scope, Trust Boundary, and Literature Note

- **Trust boundary:** Zero external computation is assumed by the theorems; all five statements are checked directly by the Lean 4.36.0 kernel and independently replayed from exported NDJSON through `leanchecker`, `leanchecker-paranoid`, and Rust `nanoda_bin` (see [`verification/VERIFICATION_RECEIPT.json`](verification/VERIFICATION_RECEIPT.json) and [`verification/nanoda.log`](verification/nanoda.log)).
- **Negative controls:** [`negative_control.lean`](negative_control.lean) (corrupted Singer set $\{0,1,3,8,12,19\} \bmod 31$) and [`neg_control_petersen.lean`](neg_control_petersen.lean) are strictly rejected by Lean (`rc != 0`); [`verify_637305.py`](verify_637305.py) and [`independent_verify_637305.py`](independent_verify_637305.py) independently cross-check the combinatorial reductions and negative controls.
- **Literature caveat:** Essential basis orders for $N_5^\infty$ appear in the combinatorial design literature (including Colbourn & Dinitz, *Handbook of Combinatorial Designs*, 2nd ed., 2007, Table IV.3.23, which was not consulted directly here). Accordingly, this package claims a self-contained, zero-import machine-checked Lean 4 proof and makes no external mathematical priority claim.

## Reproducibility

```bash
bash verify.sh
```

Requires Lean 4.36.0 (`lean`, `leanexport`, `leanchecker`, `leanchecker-paranoid`, `nanoda_bin` if replaying independent kernels) and Python 3.
