# Lean proofs of the essentiality of 32, 33 and 34 in $N_5^\infty$

**Correction (1 January 2027).** We omitted Ling and Colbourn’s 1996 paper. We have not read it. [Luc Teirlinck’s review](https://zbmath.org/1161257) credits them with determining the minimal generating set for $N_5^\infty$. Our contribution here is a formal proof of the three cases.

**Author:** BIOS × Delirium Research Lab  
**Verification:** Zero-import Lean 4.36.0 + `leanchecker` + `leanchecker-paranoid` + Rust `nanoda_bin` (only `{propext, Classical.choice, Quot.sound}`; zero `sorry`, zero `native_decide`, zero `Lean.ofReduceBool`)

## Summary of Formalized Theorems

Let $N_5^\infty = \{1\} \cup \{v \in \mathbb{N} : v \ge 5\}$. In [`PbdEssential323334.lean`](PbdEssential323334.lean), a nontrivial pairwise balanced design on $v$ points with block sizes in $\{5, \dots, v-1\}$ is defined as `PbdEssential323334.NontrivialPBD5 v`: a list of duplicate-free blocks of `Fin v`, each of length $5 \le |B| < v$, such that every pair of distinct points $x \neq y \in \mathrm{Fin}\,v$ lies in a unique block index.

The following statements are proved in Lean without external imports.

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
- **Sources.** The review of A. C. H. Ling and C. J. Colbourn, *Concerning the generating set of $\mathbb{Z}_{\ge n}$*, Congr. Numer. 114 (1996), 65–72, does not list the individual orders. We have not checked Table IV.3.23 of the *Handbook of Combinatorial Designs*.

### How the three orders follow from earlier work

[Ling’s thesis, Theorem 26, p. 27](https://uwspace.uwaterloo.ca/bitstreams/1f511ee8-219d-4dac-b725-dbbf66d7e57c/download#page=41) lists $32,33,34$ among the definite exceptions for block sizes $\lbrace 5,6,7\rbrace$. Here is why allowing larger proper blocks makes no difference.

Fix a block $B$ of size $k$ and a point $x$ outside it. The $k$ blocks joining $x$ to the points of $B$ meet one another only at $x$. Each contains at least four points besides $x$, so $v-1\ge4k$. This leaves only $k=8$ to check, at $v=33,34$.

- At 33 all eight joining blocks must have size 5 for every $x$. The blocks other than $B$ through a fixed point of $B$ would partition the 25 outside points into groups of four.
- At 34 there is one extra point to account for at each $x$. A further block through $x$ would need at least four more points, so exactly one joining block has size 6 and the other seven have size 5. The size-6 blocks meeting $B$ would partition the 26 outside points into groups of five.

Both partitions are impossible.

## Reproducibility

```bash
bash verify.sh
```

Requires Lean 4.36.0 (`lean`, `leanexport`, `leanchecker`, `leanchecker-paranoid`, `nanoda_bin` if replaying independent kernels) and Python 3.
