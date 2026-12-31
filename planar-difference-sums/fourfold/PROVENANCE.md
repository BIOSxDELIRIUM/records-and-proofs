# PROVENANCE — Unconditional Fourfold Sums of Punctured Cyclic Planar Difference Sets (k >= 5)

- **Work ID:** `fourfold_planar_difference_sets`
- **Location:** `planar-difference-sums/fourfold`
- **Discovered / Produced By:** BIOS × Delirium Research Lab (Claude, Codex, and Gemini proof & verification pipeline)
- **Discovery Date (UTC):** `2026-12-29T02:13:00Z`
- **Verified Date (UTC):** `2026-12-29T23:04:51Z`
- **Verification Class:** `lean_dual_kernel`
- **Public Status:** `staged_for_records_and_proofs`

Unconditional Lean 4 proof (zero Mathlib, zero sorry, standard axioms {propext, Classical.choice, Quot.sound} only) that 4(D \ {p}) = Z/(k^2+k+1)Z for every cyclic planar difference set D of order k >= 5 and every p in D, replayed through leanchecker, leanchecker-paranoid, and the independent Rust kernel nanoda_bin under both Lean 4.37.1 and Lean 4.36.0.

## 1. System Attribution (What Found What)

| System Component / Model / Lane | Contribution | Date (UTC) | Primary Artifact |
|---|---|---|---|
| Fourfold proof & Lean 4 formalization | Constructed unconditional proof (Hall multiplier, characteristic-3 idempotents, divided differences, quotient Cayley graph) and complete 12,483-line zero-Mathlib Lean 4 file | `2026-12-29T23:04:51Z` | `FourfoldCompleteKernel.lean` |
| Independent multi-kernel verification & preprint packaging | Replayed under Lean 4.37.1 + Lean 4.36.0 through leanexport, leanchecker, leanchecker-paranoid, and Rust nanoda_bin; typeset amsart preprint and finite controls | `2026-12-31T00:48:00Z` | `verification/VERIFICATION_RECEIPT.json` |
| Bibliographic verification | Live zbMATH Open API v1 verification of Zbl 0862.05013 (KS90 verbatim summary) and Zbl 0997.05016 (Lindstrom 2002) | `2026-12-31T01:07:42Z` | `KS90_VERIFIED.md` |

## 2. Verification Checks Passed

| Check | Tool / Kernel / Oracle | Verdict | Receipt / Log |
|---|---|---|---|
| Lean 4.37.1 compile & axiom audit | lean 4.37.1 (zero Mathlib, 0 sorry, 830 axiom reports) | PASS (propext, Classical.choice, Quot.sound only) | `verification/lean_compile.log` |
| Official external checkers | leanexport + leanchecker + leanchecker-paranoid | PASS (exit 0) | `verification/leanchecker.log` |
| Independent Rust kernel replay | nanoda_bin (unpermitted_axiom_hard_error=true, 7,082 decls on 4.37.1; 6,542 decls on 4.36.0) | PASS (0 errors) | `verification/nanoda.log` |
| Finite sharpness controls (k=2,3,4,5,7) | verification/verify_lean.py --controls-only | PASS (all_controls_passed=true) | `verification/VERIFICATION_RECEIPT.json` |
| Bibliographic verbatim audit | zbMATH Open REST API v1 (Zbl 0862.05013, Zbl 0997.05016) | PASS (HTTP 200) | `KS90_VERIFIED.md` |

## 3. Primary Artifacts

| Relative Path | Bytes | SHA-256 |
|---|---:|---|
| `README.md` | `7319` | `b01926881054c115f9119cf0dadbd0b2c9c91adc63e239296a19ab65ee4dcf62` |
| `KS90_VERIFIED.md` | `3008` | `4599a80406acdbb1afe756668aa61ed36210fcfd728e763164e8a7328633f2a7` |
| `CITATION.cff` | `1167` | `0b06e76fb7b895becdffe5105ea6d3e8de6284d65fa46fec9ab8b29a6ab47ec5` |
| `LICENSE-CODE` | `1086` | `1646d9ec92e3baeb3180c1ff5ef7d3686f7e8fef757032e5e8afcbd385ffa6c6` |
| `LICENSE-TEXT` | `1091` | `36b900e9913619ab1a18b3c6731253a3c1ff9996180dcfffbacb7ab7fd62dca6` |
| `FourfoldCompleteKernel.lean` | `563808` | `61dd5fabc1b4f27e2f72748b7df54cc971c2b208782c8445749484f11552dfb5` |
| `fourfold_planar_difference_sets.tex` | `44421` | `54429a3a21dbe98d3c0ab04abff476307ed86940dc789488e2b05f488f8742a6` |
| `fourfold_planar_difference_sets.pdf` | `168398` | `fb3b50770adef914752aa6e2b0562ef82ed4af33f583a63e94bc6872f0aca76c` |
| `verification/verify_lean.py` | `14951` | `2dd6440e48a53e5ffc2fbbf530a8a7d19138551483b67c8f3505f1a4b80da8be` |
| `verification/nanoda.json` | `402` | `96753963391aeb16de3f64997fe9c95d83401747c82a4dafbbb1283ecd9a97d7` |
| `verification/lean_compile.log` | `132297` | `7629a6b2a90ec32b870e4cd9edcf18bc497a4184c0b06597fd781766f924c27d` |
| `verification/leanchecker.log` | `414` | `401b02ca2dea500059f2315a0f637fe655953a5c061485bd552e6fe5d94c53b1` |
| `verification/nanoda.log` | `1614` | `8a41f29b2b8d831e3211f91384b6a961985061f969dc256ffb76a989f62c8a93` |
| `verification/VERIFICATION_RECEIPT.json` | `6450` | `6d25eb253a5b711097f9e516a6003cfa5ac05b20c6e0835e1fb2e8d2af860e88` |

## 4. Release & Publication Boundary

Signed strictly as BIOS × Delirium Research Lab. Published via git push to BIOSxDELIRIUM/records-and-proofs and Software Heritage Save Code Now (no GitHub Release, no Zenodo trigger).
