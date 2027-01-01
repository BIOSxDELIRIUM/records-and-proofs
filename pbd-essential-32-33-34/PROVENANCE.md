# PROVENANCE — Lean proofs of the essentiality of 32, 33 and 34 in N_5^infty (Lean 4.36.0)

- **Work ID:** `helium:pbd-essential-32-33-34-637305`
- **Location:** `BIOSxDELIRIUM/records-and-proofs/pbd-essential-32-33-34`
- **Discovered / Produced By:** BIOS × Delirium Research Lab
- **Discovery Date (UTC):** `2026-12-25T12:30:00Z`
- **Verified Date (UTC):** `2026-12-31T02:30:00Z`
- **Verification Class:** `lean_dual_kernel`
- **Public Status:** `staged_for_live_release`

Unconditional zero-import Lean 4.36.0 proofs that no nontrivial pairwise balanced design with block sizes in {v >= 5} exists on 32, 33, or 34 points (establishing essentiality of 32, 33, and 34 in N_5^infty), paired with a non-vacuity positive control on 31 points via PG(2,5) and independent kernel verification through leanchecker, leanchecker-paranoid, and nanoda. A formalization of a known result: L. Teirlinck's review (zbMATH 1161257) credits A. C. H. Ling and C. J. Colbourn (1996) with the minimal generating set of N_5^infty.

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
| `CITATION.cff` | `1358` | `e5f279b8638e396679c6d67509a4203c2a12d5671a48ba3bc3b679aa54b6f5ed` |
| `LICENSE-CODE` | `1086` | `1646d9ec92e3baeb3180c1ff5ef7d3686f7e8fef757032e5e8afcbd385ffa6c6` |
| `LICENSE-TEXT` | `986` | `0569d392595b08f9b2e627799bc5db5afbbb21f977d6c74bce99c9bdac14302c` |
| `PbdEssential323334.lean` | `190492` | `e97fdc4ea9e73f7cd37bf6c8528b947688eeb6ece743b88e5739c5dddfe52a72` |
| `README.md` | `4610` | `151ad71f001e1262b10d3671343aab8f100db4672cfb048ce59455093713fe67` |
| `independent_verify_637305.py` | `18375` | `209bfb747b95d98b31cde9643d839184c372fcf4156fabd0207e7180ffcbd858` |
| `lean-toolchain` | `25` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `neg_control_petersen.lean` | `1780` | `a8219e4d84878fbe8ccdf512d1ff6f4e19f8c220011b763c199ed61a2b6eb133` |
| `negative_control.lean` | `825` | `207d61027013ef202a736e2b830fa2e9784e6980b83a78a52e501af5933a8bc6` |
| `verification/VERIFICATION_RECEIPT.json` | `1430` | `fa8216aaf8a95d5dec6301d9d5dc2b57ec354d18ed35aa88292af9667d28a73b` |
| `verification/lean_compile.log` | `502` | `495671fc717c6178e1d3ac4c12a50eee4d5805ac258f16e6b5ff5feb86124aba` |
| `verification/nanoda.log` | `1009` | `25caa9493e7b9e5d61b71b74f2fa09bb4d606692e9fbb6b464a29875980a4ba8` |
| `verify.sh` | `743` | `8305b6f2261461c0c55fc3b3636263fe6375691130e16e6c1f804165eb88b344` |
| `verify_637305.py` | `13254` | `feb0d29b80a5ae954d4ca731ff398d9c2b047e566de1550271c6456b8f867f61` |

## 4. Release & Publication Boundary

Prepared for publication to BIOSxDELIRIUM/records-and-proofs and Software Heritage archival under BIOS × Delirium Research Lab release policy. No Zenodo deposit, no GitHub Release, no third-party PR.
