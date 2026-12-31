# PROVENANCE — Sharpness of Hajos' Cycle-Decomposition Bound for 4-Regular Graphs and Extremal Family G_p (Lean 4.36.0)

- **Work ID:** `helium:hajos-4reg-sharpness-4061286`
- **Location:** `BIOSxDELIRIUM/records-and-proofs/hajos-4reg-sharpness`
- **Discovered / Produced By:** BIOS × Delirium Research Lab
- **Discovery Date (UTC):** `2026-12-25T12:30:00Z`
- **Verified Date (UTC):** `2026-12-31T02:30:00Z`
- **Verification Class:** `lean_dual_kernel`
- **Public Status:** `staged_for_live_release`

Zero-import Lean 4.36.0 formalization of cycle-decomposition bounds for simple 4-regular graphs: base sharpness on K_5 and T_6, universal 2-cycle decomposition for all simple 4-regular graphs on n = 7 and n = 8 vertices, strict Hajos bound for all Hamiltonian 4-regular graphs with n = 11 or n >= 13, 2-edge-cut lower bound c(G) >= 3 with exact n = 10 witness, and an infinite connected simple 4-regular family G_p on n = 9p + 11 vertices with exact c(G_p) = 4p + 4 = (4n - 8)/9.

## 1. System Attribution (What Found What)

| System Component / Model / Lane | Contribution | Date (UTC) | Primary Artifact |
|---|---|---|---|
| BIOS × Delirium Research Lab (combinatorics formalization lane) | Constructed zero-import Lean 4.36.0 proof, negative controls, and independent verification scripts | `2026-12-25T18:06:19Z` | `Hajos4Reg.lean` |
| Independent Multi-Kernel Replay Pipeline (Lean 4.36.0 + leanchecker + leanchecker-paranoid + nanoda_bin) | Re-compiled from clean source, exported headline declarations via leanexport, verified 3677 declarations with strict standard axioms only | `2026-12-31T02:30:00Z` | `verification/VERIFICATION_RECEIPT.json` |

## 2. Verification Checks Passed

| Check | Tool / Kernel / Oracle | Verdict | Receipt / Log |
|---|---|---|---|
| Zero-import Lean 4.36.0 compilation (zero sorry/native_decide/ofReduceBool) | lean 4.36.0 | PASS | `verification/lean_compile.log` |
| Independent C++ kernel replay (standard + paranoid) | leanchecker + leanchecker-paranoid | PASS | `verification/VERIFICATION_RECEIPT.json` |
| Independent Rust kernel replay (3677 declarations, unpermitted_axiom_hard_error=true) | nanoda_bin | PASS | `verification/nanoda.log` |

## 3. Primary Artifacts

| Relative Path | Bytes | SHA-256 |
|---|---:|---|
| `CITATION.cff` | `1049` | `6f34f69834fbc2813e6a0c5c3a78f518424642ef3b664429978f3b34e30a8269` |
| `Hajos4Reg.lean` | `194512` | `38b25ee760f83c65a4a7341d7577c5d25d397de53c6b4beb4e44c4c1c3b08493` |
| `LICENSE-CODE` | `1086` | `1646d9ec92e3baeb3180c1ff5ef7d3686f7e8fef757032e5e8afcbd385ffa6c6` |
| `LICENSE-TEXT` | `1011` | `280ec68ceb7a416c766d81027153ca89f6a74305bdb9c6fa00b4c6c899df0068` |
| `README.md` | `3551` | `5f751db93fc47524ded49fa2c3d9510170dd655458a591d2624af5d4e3d435ed` |
| `check_axioms_4061286.lean` | `194961` | `9c81bd9ce1e42c4981d5b00f087338f4f3ec2ffc19124f57b68d14e4741b5eb4` |
| `hajos4reg.rs` | `37217` | `2454ad6d25a81a53807ebdddfd998d57165e1c4a230b71279361f15a9fbc3853` |
| `lean-toolchain` | `25` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `neg_4061286_g0.lean` | `2523` | `bd3cdbdd8a50a51a5908b1f86c3b95aa84e3526dd24e77b6db7986e179d8c512` |
| `negative_control.lean` | `3276` | `489f180dc524710026b02356c84f76951c78aafe4036a2f4219f7c10d0e2b779` |
| `verification/VERIFICATION_RECEIPT.json` | `1615` | `9e8efa426bff662ba0fc7f84ee3f4b0e0b2639324da367a325ca58ce5dafebd6` |
| `verification/lean_compile.log` | `15` | `cc632c77a05d2dcd5624d7622fb2288da169368a2fca88ff565ecf1d71cdcf46` |
| `verification/nanoda.log` | `5051` | `e087fb5a47b401de4c0578de6372b1e9e1ba940623c28bf06a6dfd77c58a3187` |
| `verify.sh` | `663` | `addc2f0ee5adc2e34193ed18c04165caca65c7e9129abfbe9d3ab4d217ffa10a` |
| `verify_4061286.py` | `17079` | `7cd767365d8e6f2fecb566b8ea2c901f46a8dda95527c676cc08d0b39fd971c9` |
| `verify_independent.py` | `13377` | `c4780209740b20d017f613037324a1e218fe8dd62fee94d05d03d0320d352f8b` |

## 4. Release & Publication Boundary

Prepared for publication to BIOSxDELIRIUM/records-and-proofs and Software Heritage archival under BIOS × Delirium Research Lab release policy. No Zenodo deposit, no GitHub Release, no third-party PR.
