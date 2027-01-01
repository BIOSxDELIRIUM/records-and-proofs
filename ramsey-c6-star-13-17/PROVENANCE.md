# PROVENANCE — Lean proofs of R(C_6, K_{1,n}) = n + 5 for 13 <= n <= 17 (Lean 4.36.0)

- **Work ID:** `helium:ramsey-c6-star-13-17-7034413`
- **Location:** `BIOSxDELIRIUM/records-and-proofs/ramsey-c6-star-13-17`
- **Discovered / Produced By:** BIOS × Delirium Research Lab
- **Discovery Date (UTC):** `2026-12-25T12:30:00Z`
- **Verified Date (UTC):** `2026-12-31T02:30:00Z`
- **Verification Class:** `lean_dual_kernel`
- **Public Status:** `staged_for_live_release`

Unconditional zero-import Lean 4.36.0 proofs of the five exact cycle-versus-star Ramsey numbers R(C_6, K_{1,n}) = n + 5 for n = 13, 14, 15, 16, 17, paired with an independent Lean textbook-definition fidelity bridge and verified through leanchecker, leanchecker-paranoid, and nanoda. All five values were published earlier by T. Dzido (2026); this work is a formalization and claims no priority for the values.

## 1. System Attribution (What Found What)

| System Component / Model / Lane | Contribution | Date (UTC) | Primary Artifact |
|---|---|---|---|
| BIOS × Delirium Research Lab (combinatorics formalization lane) | Constructed zero-import Lean 4.36.0 proof, negative controls, and independent verification scripts | `2026-12-25T18:06:19Z` | `RC6Star.lean` |
| Independent Multi-Kernel Replay Pipeline (Lean 4.36.0 + leanchecker + leanchecker-paranoid + nanoda_bin) | Re-compiled from clean source, exported headline declarations via leanexport, verified 3796 declarations with strict standard axioms only | `2026-12-31T02:30:00Z` | `verification/VERIFICATION_RECEIPT.json` |

## 2. Verification Checks Passed

| Check | Tool / Kernel / Oracle | Verdict | Receipt / Log |
|---|---|---|---|
| Zero-import Lean 4.36.0 compilation (zero sorry/native_decide/ofReduceBool) | lean 4.36.0 | PASS | `verification/lean_compile.log` |
| Independent C++ kernel replay (standard + paranoid) | leanchecker + leanchecker-paranoid | PASS | `verification/VERIFICATION_RECEIPT.json` |
| Independent Rust kernel replay (3796 declarations, unpermitted_axiom_hard_error=true) | nanoda_bin | PASS | `verification/nanoda.log` |

## 3. Primary Artifacts

| Relative Path | Bytes | SHA-256 |
|---|---:|---|
| `CITATION.cff` | `1355` | `a499bea765dc2603a58fb361aea8699e8b781b594d7147e94843c280f22d2256` |
| `LICENSE-CODE` | `1086` | `1646d9ec92e3baeb3180c1ff5ef7d3686f7e8fef757032e5e8afcbd385ffa6c6` |
| `LICENSE-TEXT` | `1010` | `9fe0d62ba6b94e2c8fc31c8e630fefddae986d7141f8c5d47eb491b90fe35ee6` |
| `RC6Star.lean` | `311551` | `62e3fbd5548c29469675181d9539080efd31be2796328c65654cc9e308ee79a4` |
| `README.md` | `3214` | `4a4265426790a874dde590c1885d57b60daae16f91dceb9a1527e8dd288f1152` |
| `fidelity_tail_7034413.lean` | `6919` | `dfc1689b2129acb6192a271fafdf1af24412ea4dabe142bdf60f8cb97a3a0b2a` |
| `lean-toolchain` | `25` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `neg_7034413_c6_n16.lean` | `1132` | `bf240f60f6cffbae650ed3db90db1f0ee92d4616fbff562539281274e848c3a0` |
| `neg_7034413_star.lean` | `1215` | `48cc6497da06717f8cda3bbcf9884964a1f7c68f36349bf4a13d0bd4de0bb836` |
| `negative_control.lean` | `1228` | `42646700938dbd71bd3569124f2155481c7851844f20e581dceb258248b5d3ba` |
| `sms_c6.rs` | `33372` | `68b7c4477a0e7d7f95d9042038f29d7bdc3842d3c32adac706db53d60a8857f3` |
| `verification/VERIFICATION_RECEIPT.json` | `1378` | `5e1f2c0b1cbce2627395743917c9798ea522a1a83a7ff77c3a4a3176b0fa1e93` |
| `verification/lean_compile.log` | `37376` | `0e585a7f93c87a948bc9e8db363ea9f760069dd0f80827a2952862ad0d9bee72` |
| `verification/nanoda.log` | `780` | `9ae68ebdb6d899f4e7ee4f872593bf536b8048ea85bdbc6b395db96a141df628` |
| `verify.sh` | `834` | `87a55580217999d11e042ae5db37a5ef9506757f4c14fdbd12dad8832c1aa96a` |
| `verify_7034413.py` | `14011` | `a48266ab3100d9cf5cc3ee1e026e860919495548d4b4b7f1f4f6b77d065cf1ec` |
| `verify_no_shortcuts.rs` | `12803` | `6677dfe357141bd7783312ac162b6c5b52e1b69b382d8fee46bdda5e9cee5b61` |
| `verify_rc6.py` | `6341` | `a800b572cc7cecce053e214831794371325580dba24025eb9f7b6750700f09ff` |
| `witnesses_c6_star.json` | `9143` | `4df1c7a819a336d7a3b92742b98f5fb937a35a8f279cf0cbcad334cbfa7c06f1` |

## 4. Release & Publication Boundary

Prepared for publication to BIOSxDELIRIUM/records-and-proofs and Software Heritage archival under BIOS × Delirium Research Lab release policy. No Zenodo deposit, no GitHub Release, no third-party PR.
