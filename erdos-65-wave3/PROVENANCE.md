# PROVENANCE — Erdos #65(ii), smaller side 3, girth at least 12: arithmetic for order bounds (n >= 82,805; nonbip >= 82,824; 4-core >= 84,068; D=9 sharp)

- **Work ID:** `erdos65_wave3`
- **Location:** `BIOSxDELIRIUM/records-and-proofs/erdos-65-wave3`
- **Discovered / Produced By:** BIOS × Delirium Research Lab
- **Discovery Date (UTC):** `2026-12-29T20:00:00Z`
- **Verified Date (UTC):** `2026-12-29T23:47:00Z`
- **Verification Class:** `lean_dual_kernel`
- **Public Status:** `staged_for_live_release`

Zero-Mathlib Lean 4.36.0 formalization of 7 headline arithmetic/monotonicity/outside/odd/D=9 theorems (verified via leanchecker, leanchecker-paranoid, and nanoda_bin across 3,030 declarations / 215,006 export lines) paired with exact Python Fraction infinite-orthant verification (585,874 total boxes visited, 294,985 terminal leaves, 0 violations). Erdos #65 status on erdosproblems.com/65 as of 2026-12-31: open.

## 1. System Attribution (What Found What)

| System Component / Model / Lane | Contribution | Date (UTC) | Primary Artifact |
|---|---|---|---|
| BIOS × Delirium Research Lab (Erdos #65 formalization lane) | Formalized 7 zero-Mathlib Lean 4.36.0 theorems and exact Python Fraction infinite-orthant coboundary audit | `2026-12-29T23:47:00Z` | `erdos65_wave3_lean436/Solution.lean` |

## 2. Verification Checks Passed

| Check | Tool / Kernel / Oracle | Verdict | Receipt / Log |
|---|---|---|---|
| Zero-Mathlib Lean 4.36.0 + leanchecker + leanchecker-paranoid + nanoda_bin (215,006 export lines, 3/3 neg controls rejected) | lean 4.36.0 + leanchecker + nanoda_bin | PASS | `verification/VERIFICATION_RECEIPT_ERDOS65_LEAN436.json` |
| Exact Python Fraction infinite-orthant coboundary partition (585,874 boxes, neg control rejected) | verify_erdos65_wave3.py | PASS | `verification/VERIFICATION_RECEIPT_ERDOS65_WAVE3.json` |

## 3. Primary Artifacts

| Relative Path | Bytes | SHA-256 |
|---|---:|---|
| `CITATION.cff` | `1227` | `4f0cba1d49fca46e62b6f31c3d0093d258c4e326771a5758196e6d868dac990a` |
| `LICENSE-CODE` | `1086` | `1646d9ec92e3baeb3180c1ff5ef7d3686f7e8fef757032e5e8afcbd385ffa6c6` |
| `LICENSE-TEXT` | `1005` | `320db4413694e7441d9434d6c1480672836604dabbb5faabab2f00e1111d581e` |
| `README.md` | `8167` | `c191144ec60b18a5a879fd6f94d791cb93551f330f7d8e4b5f8f58544c99ca8a` |
| `erdos65_wave3_lean436/Erdos65Wave3.lean` | `78` | `acc527888e0fcc084e5df534c83410a06077b349bcce64756653eff0c88c6285` |
| `erdos65_wave3_lean436/Erdos65Wave3/Bounds.lean` | `15703` | `786fc2296eb24e6a2a7acc5575008049c47bd3884069bfc1c98b3e1bf22a015e` |
| `erdos65_wave3_lean436/Erdos65Wave3/Core.lean` | `4097` | `e145aa09f7d3d93d6734a86bd464d82c2f1b296c7f24cd5c981a342de23eb85a` |
| `erdos65_wave3_lean436/Erdos65Wave3/GapD9.lean` | `9706` | `4ad5cca25e0e7496d86e804378d4ae884ddd63417ee950ee3c370701acd090a4` |
| `erdos65_wave3_lean436/Solution.lean` | `3854` | `8994d7f3b589c16c59eeeb57e282d132b3f9083b4781a69c8193989c32c41d89` |
| `erdos65_wave3_lean436/lakefile.toml` | `200` | `2510169705fb7c2ea746699c3c59d453ef3af52be3414c24a11fc29daa43557e` |
| `erdos65_wave3_lean436/lean-toolchain` | `25` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `heavy.json` | `2229` | `3f1254bc6526c71a55a413b470ee781cf431af08f0de5836a485db3c8dedafd9` |
| `neg_controls/neg_PoisonedNonbip82825.lean` | `247` | `082da8ca9b1fa7074119ffc77079e84d8c0d86709560853f33cc31d7076c5451` |
| `neg_controls/neg_PoisonedOrder82806.lean` | `209` | `a00d1e150e48555535bcfa3847a5ee03d191fe2adb6aff4644f775c494f1b50d` |
| `neg_controls/neg_PoisonedSorry.lean` | `89` | `07d307a07cbfe9636879cb75aed0fcddc33395a893b3d49609cd1c820b7038ed` |
| `verification/VERIFICATION_RECEIPT.json` | `883` | `ed468d06a7ed1f8f01a5ce7d5264cb97ada9fb6312db9fc6b3e6316d8e5da3cf` |
| `verification/VERIFICATION_RECEIPT_ERDOS65_LEAN436.json` | `1162` | `0e67187266c4ee532981c1f860b2a6f54b0960ae31803a8a42c53d08a8b5b3da` |
| `verification/VERIFICATION_RECEIPT_ERDOS65_WAVE3.json` | `1603` | `c7e87b734a69ddcb88a1050f97fadbf49c48f0d5dd11fc90223c1f6e23d65195` |
| `verification/comparator_erdos65.json` | `465` | `90bb6ee8c1cb9d56a1ec603fe07722ee35d87150173ce796fc629a12388b3261` |
| `verification/lean_compile.log` | `189` | `d8811af2e82210ca4b1aa6ff11b14fd4804e20237248448b97ab2780fed3a2f7` |
| `verification/nanoda.log` | `10117` | `fa3b4014a5503b369abb924c3f494ba19d52c5a998cfed9d39bac1238c37f93b` |
| `verify_erdos65_wave3.py` | `18262` | `b1589bb2aa17b10f1660ef2ec37c8a0a3d4e29836039737ccb97d029c99c95a0` |

## 4. Release & Publication Boundary

Prepared for publication to BIOSxDELIRIUM/records-and-proofs and Software Heritage archival under BIOS × Delirium Research Lab release policy. Erdos #65 remains open on erdosproblems.com/65; no Zenodo deposit, no GitHub Release, no third-party PR.
