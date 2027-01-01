# PROVENANCE — Takemura SNF Track C — Integral Cokernel Decomposition, mod-d Obstruction, p <= 10M Census (1,630 Witnesses), and 40-Theorem Lean 4.36.0 + nanoda Certification

- **Work ID:** `takemura_track_c_v2`
- **Location:** `BIOSxDELIRIUM/records-and-proofs/takemura-snf-track-c`
- **Discovered / Produced By:** BIOS × Delirium Research Lab
- **Discovery Date (UTC):** `2026-12-30T00:40:00Z`
- **Verified Date (UTC):** `2026-12-31T03:36:00Z`
- **Verification Class:** `lean_dual_kernel`
- **Public Status:** `staged_for_live_release`

Integral Z[G]-equivariant cokernel decomposition of Takemura's primitive-root circulant matrix T_p, odd-prime comparison with Cl^-(Q(zeta_p)), general mod-d non-isomorphism criterion (Theorem 3), exhaustive pure-integer census up to p <= 10,000,000 (1,630 certified witnesses across ell in {3,5,7,11,13,17,19} including 3 rank-3 witnesses), and 40 zero-Mathlib Lean 4.36.0 theorems replayed through leanchecker, leanchecker-paranoid, and Rust nanoda_bin (3,387 declarations, 288,884 export lines, 0 errors, standard axioms only) + 6/6 rejected negative controls.

## 1. System Attribution (What Found What)

| System Component / Model / Lane | Contribution | Date (UTC) | Primary Artifact |
|---|---|---|---|
| BIOS × Delirium Research Lab (algebraic number theory & Lean 4.36 lane) | Proved Theorems 1-3, executed exact census to p <= 10,000,000 (1,630 witnesses), and formalized 40 zero-Mathlib Lean 4.36.0 theorems (7 universal + 30 rank-2 + 3 rank-3 cube witnesses) + 6 negative controls | `2026-12-30T00:40:00Z` | `takemura_thm3_lean436/Solution.lean` |
| Independent Multi-Kernel Replay Pipeline (Lean 4.36.0 + leanchecker + nanoda_bin) | Rebuilt from clean source and verified 3,387 declarations (288,884 export lines, sha256 63246c53...) in leanchecker, leanchecker-paranoid, and nanoda_bin with strict standard axioms only and 6/6 negative controls rejected | `2026-12-31T03:36:00Z` | `verification/VERIFICATION_RECEIPT.json` |

## 2. Verification Checks Passed

| Check | Tool / Kernel / Oracle | Verdict | Receipt / Log |
|---|---|---|---|
| Zero-Mathlib Lean 4.36.0 lake build (warningAsError=true, 40 theorems, standard axioms only) | lean 4.36.0 | PASS | `verification/lean_compile.log` |
| Independent C++ kernel replay (standard + paranoid) | leanchecker + leanchecker-paranoid | PASS | `verification/leanchecker.log` |
| Independent Rust kernel replay (3,387 declarations, 0 errors) | leanexport + nanoda_bin | PASS | `verification/nanoda.log` |
| 6/6 poisoned negative controls rejected | lean 4.36.0 (-DwarningAsError=true) | PASS (6/6 rejected) | `verification/VERIFICATION_RECEIPT.json` |
| Exhaustive pure-integer p <= 10,000,000 census (28 landmarks doubly verified via Dirichlet & ideal HNF) | Pure-integer C + Python cross-check | PASS (1,630 witnesses) | `theorem3_extended_10m_receipt.json` |

## 3. Primary Artifacts

| Relative Path | Bytes | SHA-256 |
|---|---:|---|
| `CITATION.cff` | `1244` | `01628631a3c67815a36b77e79aacfefe3b5d554c2129e71afce45ea93ef225c3` |
| `LICENSE-CODE` | `1086` | `1646d9ec92e3baeb3180c1ff5ef7d3686f7e8fef757032e5e8afcbd385ffa6c6` |
| `LICENSE-TEXT` | `1121` | `663eac0ab72e8d73c627d9850e64e3175cccc0629041dd6b76409bb754f38bcb` |
| `README.md` | `5029` | `8d3281c056b6620cf8f5e198f1f9b67fb5be3539e96e5f31c2240702f42165d2` |
| `WAVE3_TAKEMURA_EXTENDED_NOTE.md` | `3749` | `79ab84f5ad9137e7900b6e7b98a3aa61026f053a2a9a0d6811525d529871786f` |
| `check_census_pari.py` | `1261` | `52c6702f4bb99a1747ebc86644a09aa77f952a7be23634c867a99701a4b1653d` |
| `comparator_thm3.json` | `1482` | `611199dc4caa3ac077123def91a34e84eb54f8fb83130c54fd843b358c555d35` |
| `gen_takemura_thm3_lean.py` | `40725` | `ccb3783d35b9f6479d2a6141089ec529207c17b950eaae93f2dbb9515478a1ba` |
| `neg_controls/neg_poisoned1022639badform.lean` | `227` | `760f808def9289bfb3cca40f8047a2c1ace4cc5ea3cdf7692d5e7c3bc17aae31` |
| `neg_controls/neg_poisoned1078919badform.lean` | `226` | `86a8a10497e74eae4cae315333b1475769c21a82ee6283b83c3611516d9bc3e0` |
| `neg_controls/neg_poisoned3299badform.lean` | `211` | `36f08e7ec0144f9cb5c0037f5202ace6d9ce4d47f3f3745914bb3952dae73b64` |
| `neg_controls/neg_poisoned4027.lean` | `326` | `07938dee67e25a3a81416ad71016706c18b19f64e3f1d9970d046da2027844bf` |
| `neg_controls/neg_poisonedrank3dup.lean` | `250` | `0d8aa17aaf9575c5e2edc634dabfc770b683ac7b6d23336c753dec8d0c72b764` |
| `neg_controls/neg_poisonedsorry.lean` | `89` | `d14e0e8d6b8dc09cb2b0747bfdf54c7922e59e3c7b4e08acfde76a03fc39b730` |
| `paper_takemura_snf_v2.tex` | `38301` | `9c538ee44db7c8e95e9c4ebbd486f3d5b0f8bd52e758b97119272074926ea1ca` |
| `paper_takemura_snf_v3_draft.pdf` | `121050` | `00065299a7431ccff9bea4110f15edac9320da2ca24882e45eadb48c15471c33` |
| `paper_takemura_snf_v3_draft.tex` | `24994` | `b3ca6eb0e5fed65471bf895211db7ab468b826d35a52302a1061341ac4a89b5a` |
| `scan_extended_1500k.py` | `7495` | `afa718f6c3d467160b929f1f870bd193776575dac12089af9bdebc9b07004c3a` |
| `scan_extended_350k.py` | `4146` | `99e32861b097793903835f59acf44e020f7e003d596ec8e5398f2ce759e236bf` |
| `scan_theorem3_examples.py` | `16642` | `c7167692e946347f2fd7ef30c23b2fe2d12a516b8e8d9c5dc3cfa9fe25d30272` |
| `takemura_thm3_lean436/Solution.lean` | `5717` | `5542a3ef7e564f21b551a7b10346a858a956c5c318cfd0171c7d9dcd1ae95e22` |
| `takemura_thm3_lean436/TakemuraThm3/Core.lean` | `21673` | `52876804f88c99f73d740661696c785f16af343e995597bbf050bbe4f9ec6d64` |
| `takemura_thm3_lean436/TakemuraThm3/Witnesses.lean` | `191821` | `6fad2fa6f89efef638a3d6fbef8669b981d465c367b232345b19aa1ae3490542` |
| `takemura_thm3_lean436/TakemuraThm3.lean` | `55` | `0459d7826ae34d735fbf7aa3874848ff6e42547b8cceae80b534715fca793f4b` |
| `takemura_thm3_lean436/lake-manifest.json` | `153` | `8847b70c442c22550be42daa5820dce1f5e06690b9c5900e514f7c746b23a116` |
| `takemura_thm3_lean436/lakefile.toml` | `200` | `16aa07b163d8c6485555c338df1419c5e9baf1e1a078bd929ca8dde4519b3614` |
| `takemura_thm3_lean436/lean-toolchain` | `25` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `theorem3_examples_receipt.json` | `11633` | `098f55045d2ff222723db5c9e0faa15de22eb6e7819892683ee2efaa8e706eba` |
| `theorem3_extended_10m_receipt.json` | `266916` | `6bb6015a87d3b4104287ad4ddb6b0874fee977037fe1056312776b59cafb2946` |
| `theorem3_extended_1500k_receipt.json` | `240594` | `94a7365d448468303a2656dfb07eb01202ca705daab77c42e84b8fd43e69def1` |
| `theorem3_extended_350k_receipt.json` | `46146` | `31d40f84f0748026539a7d609d3e8e3f6a9a17a1c4a1b6537019153757d6a313` |
| `verification/VERIFICATION_RECEIPT.json` | `1499` | `1ca273afec28564cd655d8990f1945a95bb95f984a53bf01f549d0727633479d` |
| `verification/lean_compile.log` | `3506` | `71cb0ae29befbcc4552bac6829fcea8341f98a2a8959ab2393f71e135888b43d` |
| `verification/leanchecker.log` | `113` | `2fab9c0defe14cdf22a067101f0076900233cdb1d03bed8faabfef893e04d5dc` |
| `verification/nanoda.log` | `6822` | `3d99c0451b3f7ba6fd90d9d9a94a288563736e87d560e0becf3cfd1d6a33d40f` |

## 4. Release & Publication Boundary

Prepared for publication to BIOSxDELIRIUM/records-and-proofs and Software Heritage archival under BIOS × Delirium Research Lab release policy. Explicitly credits Zixuan He (doi:10.5281/zenodo.25258373), Schoof (1998), Queme (2007), and Taniguchi (2008) with zero priority claim on p = 23 or h_p^- = 1; no Zenodo deposit, no GitHub Release, no third-party PR.
