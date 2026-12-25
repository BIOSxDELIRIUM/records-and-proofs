# Lean proofs

Lean 4.36.0 with Mathlib v4.36.0, the versions of Henry Cohn's [line-packings](https://github.com/henrycohn/line-packings).

| theorem | what it says |
|---|---|
| `packing_half` | for every v >= 1 there are (2v)^2 subspaces of dimension v in R^(2v) with all squared chordal distances at least v/2 |
| `optimal_half` | among 2v^2 + v + 1 or more of them two have squared distance at most v/2 |
| `packing_half_even` | in dimension 4u there are two more, (4u)^2 + 2 |
| `packing_half_hadamard` | a Hadamard matrix of order v gives m^2 + m - 2 subspaces, m = 2v |
| `packing_R6`, `optimal_R6` | 36 subspaces of dimension 3 in R^6 with 3/2; no 22 can do better |
| `packing_R9`, `optimal_R9` | 50 subspaces of dimension 4 in R^9 with 20/9; no 46 can do better |
| `packing_R11`, `optimal_R11` | 70 subspaces of dimension 4 in R^11 with 28/11; no 67 can do better |
| `packing_5_2_17`, `optimal_5_2` | 17 planes in R^5 with 6/5; no 16 can do better |
| `packing_8_2_44`, `optimal_8_2` | 44 planes in R^8 with 3/2; no 37 can do better |
| `packing_7_2_29`, `packing_7_3_31`, `packing_8_3_39`, `packing_10_3_57`, `packing_10_4_59`, `packing_11_3_67`, `packing_13_5_92` | N subspaces of dimension n in R^m, in the order m, n, N, on the orthoplex bound; with `optimal_7_2` and so on |
| `packing_golay`, `optimal_golay` | 243 subspaces of dimension 11 in R^22 with all pairwise squared chordal distances equal to 243/44, attaining the simplex bound; no 243 or more can do better |

A subspace is given by its orthogonal projection: `IsProj n P` says that the real matrix P is symmetric, P^2 = P and tr P = n. The squared chordal distance is `chordalSq n P Q` = n - tr(PQ).

## Check them

    cd lean
    lake exe cache get
    lake build
    lake env lean Axioms.lean

The last command prints the statements and the axioms. They must be `propext`, `Classical.choice` and `Quot.sound`, the three axioms of ordinary mathematics in Lean. There is no `sorry` and no `native_decide`: the kernel itself does all computations.

The half-dimensional theorems take a few seconds, the exact packings one minute, R^9 about two minutes, R^11 about eight minutes and the packings of `More.lean` about five minutes on four threads. One process needs up to 3.5 GB of memory; with 8 GB set `LEAN_NUM_THREADS=2`.

The workflow [lean](https://github.com/BIOSxDELIRIUM/records-and-proofs/actions/workflows/lean.yml) does the same on a clean machine of GitHub. Then it checks the theorems a second time with [nanoda](https://github.com/ammkrn/nanoda_lib), a kernel written independently in Rust (`tools/nanoda.sh`).

## What to read

To know what is proved, read `Defs.lean` up to `dimS` and the theorems at the end of `Half.lean`, `Exact.lean`, `R9.lean`, `R11.lean`, `More.lean` and `Golay.lean`. Nothing else needs to be believed.

- `Half.lean`: the explicit construction of [half](../half), from the definitions to the theorems.
- `Bound.lean`: the orthoplex bound, the simplex bound (`simplex_bound`), and the equations between the extra members of the groups that follow from the others. Both bounds were proved in Lean before us by B. Meadows (`chs_simplex` and `chs_orthoplex` in [packing-records](https://github.com/TheBenMeadows/packing-records/blob/6c3b76a141962aced06755d932a1c5f96a14d69c/lean/Packing/Grassmannian.lean), 13 November 2026); we learned of it later. New here, as far as we know, is that they are attained.
- `Golay.lean`: the 243 subspaces of dimension 11 in R^22 from the ternary Golay code ([golay243](../golay243)) and their optimality on the simplex bound. Uses `Newton.exists_zero` for the flat even function `g` on Z/11 and checks the perfection of the code in the kernel.
- `Newton.lean`, `Linearize.lean`, `System.lean`, `Assemble.lean`: an approximate solution with an approximate inverse of the Jacobian has an exact solution next to it. This is the argument of [orthoplex](../orthoplex) for R^9 and R^11, with constants chosen for Lean.
- `Table.lean`, `Packed.lean`, `Check.lean`, `Soundness.lean`: the arithmetic. A row of a matrix is stored as one long integer, so that the kernel multiplies rows with a few operations on large numbers.
- `Exact.lean`: two packings with exact coordinates from [tight](../tight). The kernel multiplies matrices with entries (a + b sqrt(3))/d.
- `Cert9`, `Cert11a`, `Cert11b` and the other folders `Cert...`: the certificates, written by `tools/generate.py` from the points in [orthoplex/points](../orthoplex/points) and [tight/points](../tight/points). R^11 has two packings with different structures. `packing_R11` uses `Cert11a`. `lake build` checks `Cert11b` too, but no theorem states the second packing.

## What is not in Lean

- That the symmetric idempotent matrices of trace n are exactly the orthogonal projections onto n-dimensional subspaces. This is standard.
- Theorem 3 of [orthoplex](../orthoplex), the limit for the number of subspaces.
- The packings of [tight](../tight) with frames or doubled groups.
- The history: who knew what before.
