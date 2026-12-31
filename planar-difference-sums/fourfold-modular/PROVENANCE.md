# PROVENANCE — Unconditional Two-Deletion Fivefold Sums (k >= 6), Order-5 Sixfold Sums, and Order-6 Cyclic Nonexistence for Planar Difference Sets (Lean 4.37.1 + nanoda)

- **Work ID:** `research:2026-12-30-fourfold-modular`
- **Location:** `BIOSxDELIRIUM/records-and-proofs/planar-difference-sums/fourfold-modular`
- **Discovered / Produced By:** BIOS × Delirium Research Lab
- **Discovery Date (UTC):** `2026-12-30T01:22:37Z`
- **Verified Date (UTC):** `2026-12-31T03:29:00Z`
- **Verification Class:** `lean_dual_kernel`
- **Public Status:** `staged_for_live_release`

Companion modular zero-Mathlib Lean 4.37.1 formalization extending planar-difference-sums/fourfold to two-point deletions: proves FiveFinal.fivefoldTwoDeleted (unconditional 5(D\{p,q})=Z_v for all k>=6), HallK5.uncenteredK5Six (k=5 sixfold), KSixImpossible.full6Impossible (no cyclic k=6), KSevenEightFive.full7/8, EvenTwoDeletion.centeredEvenZero, and FourfoldSignatureCheck.exactChallenge. Replayed cleanly across 23 modules through lean 4.37.1, leanexport (1184104 lines), leanchecker, leanchecker-paranoid, and Rust nanoda_bin (7669 declarations, 0 errors, standard axioms only).

## 1. System Attribution (What Found What)

| System Component / Model / Lane | Contribution | Date (UTC) | Primary Artifact |
|---|---|---|---|
| BIOS × Delirium Research Lab (planar difference sets Lean 4.37.1 lane) | Authored 22 modular zero-Mathlib Lean 4.37.1 modules proving unconditional two-deletion fivefold coverage (k>=6), k=5 sixfold, k=6 cyclic nonexistence, and independent challenge-signature equivalence | `2026-12-30T01:22:37Z` | `FourfoldProof/FiveFinal.lean` |
| Independent Multi-Kernel Replay Pipeline (Lean 4.37.1 + leanchecker + nanoda_bin) | Cleanly compiled all 22 modules + AllHeadlines.lean and verified 11 headline theorems (7669 declarations, 1184104 export lines, sha256 2d78e9586ae9...) in leanchecker, leanchecker-paranoid, and nanoda_bin with strict standard axioms only | `2026-12-31T03:29:00Z` | `verification/VERIFICATION_RECEIPT.json` |

## 2. Verification Checks Passed

| Check | Tool / Kernel / Oracle | Verdict | Receipt / Log |
|---|---|---|---|
| Zero-Mathlib Lean 4.37.1 clean compilation (22 modules + AllHeadlines, 11 targets, standard axioms only) | lean 4.37.1 | PASS | `verification/lean_compile.log` |
| Independent C++ kernel replay (standard + paranoid) | leanchecker + leanchecker-paranoid | PASS | `verification/leanchecker.log` |
| Independent Rust kernel replay (7669 declarations, 0 errors) | leanexport + nanoda_bin | PASS | `verification/nanoda.log` |

## 3. Primary Artifacts

| Relative Path | Bytes | SHA-256 |
|---|---:|---|
| `AllHeadlines.lean` | `300` | `ff6b6bd61afa3ba4c2e13bcaad2dca44ec6d1ed59d31e0f4c22a7b1413445667` |
| `CITATION.cff` | `1310` | `31d47ad472b2799d0c9be5322e25dd21e9856f7bb63f76f822a02c3aa8e69c66` |
| `FourfoldProof/Base.lean` | `254745` | `b6fbb11a050b1f55548c82a2076e1067100ca4315ba2d65ab6c51a6dbc95f8f8` |
| `FourfoldProof/ChallengeSignature.lean` | `873` | `e54e400b4cf24a6dad25052741a6905a883938c2fadb23948ee113e2691ddd76` |
| `FourfoldProof/Closure.lean` | `309228` | `2ef82ffc0e29d29004692cda3e6123da840a272de641d18a3c2509fe7ea4a8a6` |
| `FourfoldProof/CombinatorialFiveArithmetic.lean` | `2609` | `46a11417065fb04d0f7799520ffa5f9cf63ad2c539c99e62a4f89fca869b7f2c` |
| `FourfoldProof/EvenTwoDeletionV2.lean` | `6791` | `f67fc8070e10f43edcfa309c7b002f94f30bc84ba9576194f49c963b0d2f5b92` |
| `FourfoldProof/FiniteIncidenceCS.lean` | `4308` | `acd807aa24f6b69a3f142093709fca9ace05090256d039f5a21dd63bdc6e317f` |
| `FourfoldProof/FiveFinal.lean` | `4909` | `a6feaccd9785182f28ca90b716b9a86d322d4af2c0ba17f5aa96530197e4f781` |
| `FourfoldProof/FiveIncidence.lean` | `7778` | `39745dc9fc1a65e06b3d8ff86983cc318193fa92a42248155fcebb52e93c143f` |
| `FourfoldProof/FiveIncidenceFiltered.lean` | `7131` | `6cbcc1a74addb6ba084a5545a59cbd4cf2a1e1e3f7dfa033d4784ba1ee332651` |
| `FourfoldProof/FiveK9.lean` | `10354` | `583352729e68dd40c86f9fed9b834a111bd635a50841e9d7b23ebd6b75c9c0d0` |
| `FourfoldProof/FiveK9Bridge.lean` | `5076` | `2636eda9ab0ba1cddacb701adbb7353ccc32663a37439ff537feaa8b0d09f049` |
| `FourfoldProof/FiveK9Correlation.lean` | `5139` | `87b2f5f34b7e0823b58e6d8ac5fb5bcd17b5a3db0f78a4a46664cdb5c3095a12` |
| `FourfoldProof/FiveLarge.lean` | `3555` | `0a60b8138210c7a84d1b13cc12cfb6fba103c042e0ec3af8fbc338d2fa865c62` |
| `FourfoldProof/FivefoldArithmetic.lean` | `5875` | `62c82d7196a2e2c51ac697e5c8bd463d4b4a13ed75ef884649f265455dd13faf` |
| `FourfoldProof/FivefoldBridge.lean` | `2352` | `a5a4abe68b2476ec27734a39fd8cc50ba5c6fb04c73cca620490525c5813d022` |
| `FourfoldProof/K5Sixfold.lean` | `11230` | `73e303b8f744d5428ce55277df8d57deeb3c84cef2f86ca54567224e464c8a2a` |
| `FourfoldProof/K6Impossible.lean` | `2604` | `40988cc2b2437f46c418324bedc1ad89205b6e3c4c3bc8f3f3dd398ea34068b3` |
| `FourfoldProof/KSevenEightFive.lean` | `36344` | `b578d1ae6fc46f8c881be00ce48fa0d59f4d06dd69c12383a363ec91a0b71f7f` |
| `FourfoldProof/KSevenEightFullV2.lean` | `11312` | `a553785880996f4290d30135228a652c5375771b4179e98ba443c097e651879b` |
| `FourfoldProof/LocalizationArithmetic.lean` | `5362` | `603635d710a8510a6f9dbb7ccc5d10b3f0743644971ab47490b7e6e13a41ddea` |
| `FourfoldProof/OddTwoDeletion.lean` | `12029` | `fc49ff0a530cf22ad29cffa227e5ccee01e0fbdc821db7d7fe611b26e2108780` |
| `FourfoldProof/SignatureCheck.lean` | `915` | `4110047f816915b39e6cb653b48b44380186541f5af8e9be99d66dcd16e7fe9f` |
| `LICENSE-CODE` | `1086` | `1646d9ec92e3baeb3180c1ff5ef7d3686f7e8fef757032e5e8afcbd385ffa6c6` |
| `LICENSE-TEXT` | `945` | `ca6c35cd1d4b853921da65e53f524a598bbc4c6964888c19fa5c4884c84d3e32` |
| `README.md` | `4595` | `709a9c2fd410bcf01d69339a860ab51d4472aaacbf24e6791cef3ddeadfad090` |
| `lean-toolchain` | `25` | `8fb7c58358b1b6d48fcc33c9b1346e0b3e1e0fca517e1e3c0f8d36860b75c205` |
| `verification/VERIFICATION_RECEIPT.json` | `1316` | `9d423c955c08814eda8d0e40c6d03a0f838280cf5994ba297eb8df5263116d85` |
| `verification/lean_compile.log` | `1154` | `9e9fbb7dc661cb0051fe9b305485100029bd7b0c16b93804281acb6485e5ee32` |
| `verification/leanchecker.log` | `113` | `8fc4e2643b37ffb052e3316810592a1154c072f5a2d649d23f824a0adbb79cc5` |
| `verification/nanoda.log` | `7462` | `18233e450006fc7818b3c6f4d2d1722825c040c14684985c0b30bf232a1e868d` |

## 4. Release & Publication Boundary

Prepared for publication to BIOSxDELIRIUM/records-and-proofs and Software Heritage archival under BIOS × Delirium Research Lab release policy. Explicitly limits Lean claims to the 11 verified theorems (excludes analytic-only proportional-deletion Fourier estimates); no global priority claim; no Zenodo deposit, no GitHub Release, no third-party PR.
