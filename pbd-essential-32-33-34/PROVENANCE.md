# PROVENANCE — PBD Essentiality of 32, 33, and 34 in N_5^infty (Zero-Import Lean 4.36.0)

- **Work ID:** `helium:pbd-essential-32-33-34-637305`
- **Location:** `BIOSxDELIRIUM/records-and-proofs/pbd-essential-32-33-34`
- **Discovered / Produced By:** BIOS × Delirium Research Lab
- **Discovery Date (UTC):** `2026-12-25T12:30:00Z`
- **Verified Date (UTC):** `2026-12-31T02:30:00Z`
- **Verification Class:** `lean_dual_kernel`
- **Public Status:** `staged_for_live_release`

Unconditional zero-import Lean 4.36.0 proofs that no nontrivial pairwise balanced design with block sizes in {v >= 5} exists on 32, 33, or 34 points (establishing essentiality of 32, 33, and 34 in N_5^infty), paired with a non-vacuity positive control on 31 points via PG(2,5) and independent kernel verification through leanchecker, leanchecker-paranoid, and nanoda.

## 1. System Attribution (What Found What)

| System Component / Model / Lane | Contribution | Date (UTC) | Primary Artifact |
|---|---|---|---|
| BIOS × Delirium Research Lab (combinatorics formalization lane) | Constructed zero-import Lean 4.36.0 proof, negative controls, and independent verification scripts | `2026-12-25T18:06:19Z` | `PbdEssential323334.lean` |
| Independent Multi-Kernel Replay Pipeline (Lean 4.36.0 + leanchecker + leanchecker-paranoid + nanoda_bin) | Re-compiled from clean source, exported headline declarations via leanexport, verified 3289 declarations with strict standard axioms only | `2026-12-31T02:30:00Z` | `verification/VERIFICATION_RECEIPT.json` |

## 2. Verification Checks Passed

| Check | Tool / Kernel / Oracle | Verdict | Receipt / Log |
|---|---|---|---|
| Zero-import Lean 4.36.0 compilation (zero sorry/native_decide/ofReduceBool) | lean 4.36.0 | PASS | `verification/lean_compile.log` |
| Independent C++ kernel replay (standard + paranoid) | leanchecker + leanchecker-paranoid | PASS | `verification/VERIFICATION_RECEIPT.json` |
| Independent Rust kernel replay (3289 declarations, unpermitted_axiom_hard_error=true) | nanoda_bin | PASS | `verification/nanoda.log` |

## 3. Primary Artifacts

| Relative Path | Bytes | SHA-256 |
|---|---:|---|
| `CITATION.cff` | `920` | `8e92b2d2b80a00cd58d0f21dd2dcd26ca7d3c282f4bc69912e780bf0466edc83` |
| `LICENSE-CODE` | `1086` | `1646d9ec92e3baeb3180c1ff5ef7d3686f7e8fef757032e5e8afcbd385ffa6c6` |
| `LICENSE-TEXT` | `986` | `0569d392595b08f9b2e627799bc5db5afbbb21f977d6c74bce99c9bdac14302c` |
| `PbdEssential323334.lean` | `190492` | `e97fdc4ea9e73f7cd37bf6c8528b947688eeb6ece743b88e5739c5dddfe52a72` |
| `README.md` | `3365` | `7bd2b8a5073673a101f416da3bda32b336f996851e7f85e218c11ecc1e9835a8` |
| `independent_verify_637305.py` | `18348` | `b99e24346e5abef3c58b3d6f2ded0082da56e53e67c8cb1773e34ed3af083fb1` |
| `lean-toolchain` | `25` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `neg_control_petersen.lean` | `1780` | `a8219e4d84878fbe8ccdf512d1ff6f4e19f8c220011b763c199ed61a2b6eb133` |
| `negative_control.lean` | `830` | `0826967d073fc4dd709cb2395b7c0ec0a35aa6246e91b85de15b85e1e71e1ed1` |
| `verification/VERIFICATION_RECEIPT.json` | `1430` | `fa8216aaf8a95d5dec6301d9d5dc2b57ec354d18ed35aa88292af9667d28a73b` |
| `verification/lean_compile.log` | `502` | `495671fc717c6178e1d3ac4c12a50eee4d5805ac258f16e6b5ff5feb86124aba` |
| `verification/nanoda.log` | `1009` | `25caa9493e7b9e5d61b71b74f2fa09bb4d606692e9fbb6b464a29875980a4ba8` |
| `verify.sh` | `743` | `8305b6f2261461c0c55fc3b3636263fe6375691130e16e6c1f804165eb88b344` |
| `verify_637305.py` | `13232` | `0fa752e72a91856ed92e0672bee361c94b1fa3c8d9059d2d983952e58060bf40` |

## 4. Release & Publication Boundary

Prepared for publication to BIOSxDELIRIUM/records-and-proofs and Software Heritage archival under BIOS × Delirium Research Lab release policy. No Zenodo deposit, no GitHub Release, no third-party PR.
