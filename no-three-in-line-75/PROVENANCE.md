# PROVENANCE — Independent Lean 4.36.0 Verification of No-Three-in-Line Grid D(75) = 150

- **Work ID:** `no3line75_lean`
- **Location:** `BIOSxDELIRIUM/records-and-proofs/no-three-in-line-75`
- **Discovered / Produced By:** BIOS × Delirium Research Lab
- **Discovery Date (UTC):** `2026-12-28T06:53:00Z`
- **Verified Date (UTC):** `2026-12-31T02:39:00Z`
- **Verification Class:** `lean_dual_kernel`
- **Public Status:** `staged_for_live_release`

Independent zero-Mathlib Lean 4.36.0 + leanchecker + leanchecker-paranoid + nanoda verification of the D(75) = 150 configuration found by Samridh (2026-12-24, Bielefeld University archive) and universal 2n upper bound.

## 1. System Attribution (What Found What)

| System Component / Model / Lane | Contribution | Date (UTC) | Primary Artifact |
|---|---|---|---|
| BIOS × Delirium Research Lab (formal verification lane) | Formalized Grid.upper, Grid.row_capacity, and N75.exact_value in zero-Mathlib Lean 4.36.0 plus C++/Python checkers for the public Bielefeld D(75)=150 configuration | `2026-12-28T06:53:00Z` | `Grid75.lean` |
| Independent Multi-Kernel Replay Pipeline (Lean 4.36.0 + leanchecker + nanoda_bin) | Compiled Geometry.lean and Grid75.lean from source and independently verified 2696 declarations in nanoda_bin with strict standard axioms only | `2026-12-31T02:39:00Z` | `verification/VERIFICATION_RECEIPT.json` |

## 2. Verification Checks Passed

| Check | Tool / Kernel / Oracle | Verdict | Receipt / Log |
|---|---|---|---|
| Zero-Mathlib Lean 4.36.0 compilation | lean 4.36.0 | PASS | `verification/lean_compile.log` |
| Independent C++ kernel replay (standard + paranoid) | leanchecker + leanchecker-paranoid | PASS | `verification/VERIFICATION_RECEIPT.json` |
| Independent Rust kernel replay (2696 declarations, standard axioms only) | nanoda_bin | PASS | `verification/nanoda.log` |

## 3. Primary Artifacts

| Relative Path | Bytes | SHA-256 |
|---|---:|---|
| `CITATION.cff` | `845` | `b65b28cae73b1205b06da1464a4a979121f700cf6a0af6d2666ad3314ee525ad` |
| `Geometry.lean` | `4679` | `330141c29f0a14dae16c89de16d0f19f1e984b19f6057ad9488b3e8a8694dd00` |
| `Grid75.lean` | `25886` | `d879186903c19842ed64ca68a8132a95952f03ee7005f6f7ae4b148d93be9a6a` |
| `LICENSE-CODE` | `1086` | `1646d9ec92e3baeb3180c1ff5ef7d3686f7e8fef757032e5e8afcbd385ffa6c6` |
| `LICENSE-TEXT` | `997` | `47b03e0247ddc763cef49b46f0e29dd9a70687b4b5bf9e6a614c9eb400ac190c` |
| `README.md` | `3111` | `482369455e4d1f3c5c8022c486a5a0aa03751d87287781013139c903de2bfff9` |
| `data/n75.enc` | `152` | `0498df462015f7a16266fa059b4a43eee524a693e58aeb1f4fe26d81cb9a037b` |
| `data/n75.json` | `1173` | `50f1900bce9ce69b956939d220731e266b8480b5afbc0a23f84727ab996952af` |
| `data/n75.txt` | `860` | `cdde1f05dbccaa773d431f3802af21113adca2ed890626fc4dabb1dffc2477d3` |
| `emitproof.py` | `1496` | `1861dc7d5d61c3c537021aa1d9fb9ba89015b35e051a52d49e30979e5d63661e` |
| `lean-toolchain` | `25` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `linecheck.cpp` | `1361` | `cf60e9aa2b6ade1579f9edf60956012b88122f3edda2436842a845269ad5c007` |
| `verification/VERIFICATION_RECEIPT.json` | `790` | `fa9c84e96a9419be1fc0a615e8f2a27c8a6e177d2e3eb918ba21813f83d17077` |
| `verification/lean_compile.log` | `77` | `4bb54681bc52f3d8a1a73e07d17770f8af17dfec801b8e7c907b9977c138ae56` |
| `verification/nanoda.log` | `846` | `bc0bb9d448f5b47cbe0cc58df6dddcda747e391136f9ffdde71e97ec8dec04d3` |
| `verify.py` | `1724` | `bdea4ce69189272c6b497e2274809ad370acd19a7822013fa9518fe8ea6bea4a` |

## 4. Release & Publication Boundary

Prepared for publication to BIOSxDELIRIUM/records-and-proofs and Software Heritage archival under BIOS × Delirium Research Lab release policy. Credits Bielefeld (2026-12-24) for the configuration; no Zenodo deposit, no GitHub Release, no third-party PR.
