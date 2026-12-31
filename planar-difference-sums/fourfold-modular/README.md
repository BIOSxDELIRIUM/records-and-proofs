# Unconditional Two-Deletion Fivefold Sums ($k \ge 6$), Order-5 Sixfold Sums, and Modular Replay for Cyclic Planar Difference Sets (Lean 4.37.1 + nanoda)

Companion zero-Mathlib Lean `4.37.1` package extending [planar-difference-sums/fourfold](https://github.com/BIOSxDELIRIUM/records-and-proofs/tree/0fb8b3d9f5127bb713ea61768b2734b6023e2e44/planar-difference-sums/fourfold) from one-point deletions (`4(D \ {p}) = Z_v`) to **two-point deletions** (`5(D \ {p, q}) = Z_v`) without assuming that $k$ is a prime power or that the projective plane is Desarguesian.

## Main Machine-Verified Theorems

All modules compile under Lean `4.37.1` with **zero Mathlib**, **zero `sorry`**, **zero `native_decide`**, and strictly standard axioms (`[propext, Classical.choice, Quot.sound]`), independently replayed through `leanexport`, `leanchecker`, `leanchecker-paranoid`, and the Rust kernel `nanoda_bin` (see `verification/VERIFICATION_RECEIPT.json`).

1. **Unconditional Two-Deletion Fivefold Sums (`FourfoldProof/FiveFinal.lean`, `FiveFinal.fivefoldTwoDeleted`):**
   For every integer $k \ge 6$, every cyclic planar difference set $D \subset \mathbb{Z}/(k^2+k+1)\mathbb{Z}$ (`D.Nodup`, `D.length = k + 1`, `DifferenceUnique`, covering all nonzero residues), and any two distinct elements $p, q \in D$, every residue $t \in \mathbb{Z}/(k^2+k+1)\mathbb{Z}$ is a sum of **five** elements of $D \setminus \{p, q\}$ (with repetitions):
   - $k = 6$: vacuous via `KSixImpossible.full6Impossible` (`FourfoldProof/K6Impossible.lean`), which proves unconditionally that no cyclic planar difference set of order $6$ exists in $\mathbb{Z}/43\mathbb{Z}$.
   - $k = 7, 8$: proved unconditionally via `KSevenEightFive.full7` and `KSevenEightFive.full8` (`FourfoldProof/KSevenEightFive.lean`, `FourfoldProof/KSevenEightFullV2.lean`).
   - $k = 9$ and $k \ge 10$: proved via purely combinatorial finite-incidence / Cauchy–Schwarz Sidon arguments (`FiveK9.fiveK9Cyclic` in `FourfoldProof/FiveK9.lean` and `FiveLarge.fiveLargeCyclic` in `FourfoldProof/FiveLarge.lean`): every `DifferenceUnique` subset $E \subset \mathbb{Z}/(m^2+3m+3)\mathbb{Z}$ of size $m \ge 8$ satisfies $5E = \mathbb{Z}/(m^2+3m+3)\mathbb{Z}$.
2. **Order-5 Two-Deletion Sixfold Sums (`FourfoldProof/K5Sixfold.lean`, `HallK5.uncenteredK5Six`):**
   For every cyclic planar difference set $D \subset \mathbb{Z}/31\mathbb{Z}$ ($k = 5$) and any distinct $p, q \in D$, every residue is a sum of **six** elements of $D \setminus \{p, q\}$.
3. **Even-Order Two-Deletion Fourfold Zero Coverage (`FourfoldProof/EvenTwoDeletionV2.lean`, `EvenTwoDeletion.centeredEvenZero`):**
   For every even $k \ge 6$ and centroid-centered cyclic planar difference set $D$, deleting any $p, q$ preserves $0 \in 4(D \setminus \{p, q\})$. (`evenCenteredLocalized` is explicitly conditional on the localization hypothesis `loc`.)
4. **Conditional Arithmetic & Bridge Lemmas (`FourfoldProof/FivefoldArithmetic.lean`, `FourfoldProof/FivefoldBridge.lean`):**
   `FivefoldArithmetic.quarter_exact` and `FivefoldBridge.quarter_counts_positive` prove count positivity conditional on an explicit `RepBound` hypothesis (no analytic Fourier bound is claimed as formalized in Lean).
5. **Independent Challenge-Signature Equivalence (`FourfoldProof/ChallengeSignature.lean`, `FourfoldProof/SignatureCheck.lean`):**
   `FourfoldSignatureCheck.exactChallenge` connects an isolated statement-only specification (`FourfoldIndependentChallenge.Statement`, importing only `Lean`) via axiom-free `rfl` lemmas (`differenceUniqueDef`, `deletedDef`, `fourSumDef`) to the modularized one-deletion fourfold proof (`FourfoldProof/Base.lean` + `FourfoldProof/Closure.lean`).

## Scope & Honesty Notes

- This package proves the **two-deletion fivefold** theorem (`k >= 6`), **order-5 sixfold**, **order-6 cyclic nonexistence**, and the modularized **one-deletion fourfold** theorem in Lean `4.37.1` + `nanoda_bin`.
- Stronger **two-deletion fourfold** coverage for arbitrary non-Desarguesian cyclic planar difference sets and higher proportional-deletion analytic Fourier estimates are **not** claimed as Lean-formalized here.
- No global priority claim is made.

## Replay

With Lean `4.37.1` (`lean`, `leanexport`, `leanchecker`, `leanchecker-paranoid`, `nanoda_bin`) on `PATH`, compile the 22 modules under `FourfoldProof/` in dependency order followed by `AllHeadlines.lean`, and inspect `verification/VERIFICATION_RECEIPT.json` for exact commands and export SHA-256.

## License

Lean formalizations: MIT ([LICENSE-CODE](LICENSE-CODE)). Documentation: CC BY 4.0 ([LICENSE-TEXT](LICENSE-TEXT)).
