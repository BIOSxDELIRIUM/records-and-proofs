# PROVENANCE — Independent Specification-Fidelity Audit of anthropics/formal-math/lattices (FIPS 203/204 + 6 Zero-Mathlib Lean 4.36.0 Theorems)

- **Work ID:** `lattices_spec_audit`
- **Location:** `BIOSxDELIRIUM/records-and-proofs/lattices-fips-spec-audit`
- **Discovered / Produced By:** BIOS × Delirium Research Lab
- **Discovery Date (UTC):** `2026-12-30T01:37:00Z`
- **Verified Date (UTC):** `2026-12-31T03:36:00Z`
- **Verification Class:** `lean_dual_kernel`
- **Public Status:** `staged_for_live_release`

Line-by-line specification-fidelity audit of anthropics/formal-math/lattices (commit 6bb031d7) covering PaperDefs/P01/Cases.lean, CryptoDefs/, Challenge/Machine.lean, PaperDefs/P02-P04, and proof/QLStatement/, backed by 6 zero-Mathlib Lean 4.36.0 theorems replayed through leanchecker, leanchecker-paranoid, and Rust nanoda_bin (3,550 declarations, 306,487 export lines, 0 errors, standard axioms only) plus 5/5 rejected negative controls.

## 1. System Attribution (What Found What)

| System Component / Model / Lane | Contribution | Date (UTC) | Primary Artifact |
|---|---|---|---|
| BIOS × Delirium Research Lab (specification audit & Lean 4.36 lane) | Audited PaperDefs/P01/Cases.lean, CryptoDefs/, Challenge/Machine.lean, PaperDefs/P02-P04, and proof/QLStatement/ at commit 6bb031d7 and formalized 6 zero-Mathlib Lean 4.36.0 theorems + 5 negative controls | `2026-12-30T01:37:00Z` | `lattices_fips_audit_lean436/Solution.lean` |
| Independent Multi-Kernel Replay Pipeline (Lean 4.36.0 + leanchecker + nanoda_bin) | Rebuilt from clean source and verified 3,550 declarations (306,487 export lines, sha256 6fcdc7dc...) in leanchecker, leanchecker-paranoid, and nanoda_bin with strict standard axioms only and 5/5 negative controls rejected | `2026-12-31T03:36:00Z` | `verification/VERIFICATION_RECEIPT.json` |

## 2. Verification Checks Passed

| Check | Tool / Kernel / Oracle | Verdict | Receipt / Log |
|---|---|---|---|
| Zero-Mathlib Lean 4.36.0 lake build (warningAsError=true, 6 theorems, standard axioms only) | lean 4.36.0 | PASS | `verification/lean_compile.log` |
| Independent C++ kernel replay (standard + paranoid) | leanchecker + leanchecker-paranoid | PASS | `verification/leanchecker.log` |
| Independent Rust kernel replay (3,550 declarations, 0 errors) | leanexport + nanoda_bin | PASS | `verification/nanoda.log` |
| 5/5 poisoned negative controls rejected | lean 4.36.0 (-DwarningAsError=true) | PASS (5/5 rejected) | `verification/VERIFICATION_RECEIPT.json` |

## 3. Primary Artifacts

| Relative Path | Bytes | SHA-256 |
|---|---:|---|
| `CITATION.cff` | `1047` | `eb6739106aaed216ab49aaf3e6a7774cc54168dc1a8bfac3db8319254cdcfb12` |
| `LATTICES_DEEP_AUDIT_CRYPTO_P02_P04_20261230.md` | `14903` | `1a026c360e13dc4c740d0ac608d9fc57fd605917a11d450111022a0232468fbb` |
| `LATTICES_QLSTATEMENT_AUDIT_20261230.md` | `9198` | `969c092e9c6f9c7f2a4b7bc2824dd17a72cc46a47aac14d5b2940b4051ad894f` |
| `LATTICES_SPEC_AUDIT_20261230.md` | `3900` | `6d1859333e99c8b5224e20a46f38726f1c13c44f1723d4aaa49e6538e0f7d448` |
| `LICENSE-CODE` | `1086` | `1646d9ec92e3baeb3180c1ff5ef7d3686f7e8fef757032e5e8afcbd385ffa6c6` |
| `LICENSE-TEXT` | `1051` | `a26a5ae50720491dff9dab0d186aac185eedf17dee23eb425d9f9b59b700d7d8` |
| `README.md` | `3007` | `9020f077873e5302c2bbe1f6bea47b247f4c9164bb68eb9dbce3f6e4502b594e` |
| `VERIFIED_QUOTES.json` | `958` | `0fc8649c2f27a64b620363ad07c0148d3476757480656013995d61d9ffa72f63` |
| `comparator.json` | `443` | `eb275bb7ed635632d73f9be63681022760f18dbe3423d43d916b7afd673dad2e` |
| `lattices_fips_audit_lean436/LatticesAudit/Defs.lean` | `4953` | `843ec992eb1b3ddaaafdeadcb714f27774a0d7e48e9dab3d040d8153138f9eff` |
| `lattices_fips_audit_lean436/LatticesAudit/MLDSADrift.lean` | `5123` | `7fb488e31d9b480756fcebed66ee1ef84122fad5319574101c62966dd19a8655` |
| `lattices_fips_audit_lean436/LatticesAudit/MLKEMDrift.lean` | `7268` | `04e9bca328795f5ef421a06476ed6f3ea0542ee8b28d09cdb8840187b4129980` |
| `lattices_fips_audit_lean436/LatticesAudit/NegacyclicRing.lean` | `12481` | `0d940f958aa32fb4742abb87c8842cc80bb9ca6f316ea11b1251dc71cc5612f9` |
| `lattices_fips_audit_lean436/LatticesAudit/SchurWeylTightening.lean` | `7764` | `265be7f69f67730f9a1454b317f2ef669026b4aa3857245381dc9730a604be71` |
| `lattices_fips_audit_lean436/LatticesAudit.lean` | `167` | `8169fb16981c972b35ed2cbf2d1dc52abe9d524bc7a7abcfdbd1f2b4f472b901` |
| `lattices_fips_audit_lean436/Solution.lean` | `4806` | `08239d6072c80b9f1c214f79813b2e692e3a708bc53cfd415f1d0fc15039fe8b` |
| `lattices_fips_audit_lean436/lake-manifest.json` | `149` | `20f19e878d3ee654a60cb1689d59f9ec4ad86f012f0f0b8fc2dba90adc148117` |
| `lattices_fips_audit_lean436/lakefile.toml` | `180` | `cd4aab1cac633f03b3ab579514860d447658624eb68993678272a209e0be0a32` |
| `lattices_fips_audit_lean436/lean-toolchain` | `25` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `neg_controls/neg_1_mldsa_range_off_by_one.lean` | `123` | `05393feb2409c7cffc55c358875d099937323bc91f2014f36e8726126e887b72` |
| `neg_controls/neg_2_mlkem_ubits_too_tight.lean` | `110` | `d8cd4b2a9f9c8e5d1f41db66dc26bbffc415fd0dce0e9a1dc06c051a97926ee2` |
| `neg_controls/neg_3_fips203_sum_wrong.lean` | `118` | `105030423234d03d2c01d8287d5a0bbac75d2eed1608c0d2907471743f94a149` |
| `neg_controls/neg_4_schur_weyl_wrong_factor.lean` | `123` | `9b1aa41e15c4b972a5d58a15429c1fd623f95da4cf1159a90e0b15b8304a256b` |
| `neg_controls/neg_5_sorry_poison.lean` | `45` | `edfa4e2c956ca52b27d70f1daa9456c4551fb8cde28c96d5e8a7b88382594f3c` |
| `verification/VERIFICATION_RECEIPT.json` | `1432` | `533990103338bdba0401bd32e109eebd3f7da68b0257ffda6d4a83f9304a8ee6` |
| `verification/lean_compile.log` | `649` | `f55c9300c2f8444094e63caa17a3515fd00e918a0e44eba541c86d32a2eef1b4` |
| `verification/leanchecker.log` | `111` | `87efeaf5f70e6419afe8309d528a900d49cbff2d35d2ad492a9530bde05e9768` |
| `verification/nanoda.log` | `14852` | `3032e949f90112ff763d1a59b94e2de83969f092580e6d1ecab68f62f98fea53` |

## 4. Release & Publication Boundary

Prepared for publication to BIOSxDELIRIUM/records-and-proofs and Software Heritage archival under BIOS × Delirium Research Lab release policy. Credits CIRG Statement #1, R. Riedinger (arXiv:2612.02416), and A. Komissarov (ad3002, doi:10.5281/zenodo.24704226); no Zenodo deposit, no GitHub Release, no third-party PR.
