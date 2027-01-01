# PROVENANCE — Metric dimension of polytope graphs with leaves on the outer face (Lean 4.36.0)

- **Work ID:** `helium:polytope-metric-dim-pendants-6644180`
- **Location:** `BIOSxDELIRIUM/records-and-proofs/polytope-metric-dim-pendants`
- **Discovered / Produced By:** BIOS × Delirium Research Lab
- **Discovery Date (UTC):** `2026-12-25T12:30:00Z`
- **Verified Date (UTC):** `2026-12-31T02:30:00Z`
- **Verification Class:** `lean_dual_kernel`
- **Public Status:** `staged_for_live_release`

Zero-import Lean 4.36.0 proofs constructing 3-connected planar examples (W_5 on 6 vertices and unique-longest-face U_8 on 8 vertices) where attaching one pendant edge to each outer-face vertex strictly increases metric dimension from 2 to 3, together with universal lower bound dim(G') >= dim(G), the Pendant Dominance Lemma, and an infinite 3-connected family G_{2t} (t >= 3, n = 8t + 1) with dim(G_{2t}) <= t and dim(G'_{2t}) >= 2t (gap >= t, ratio >= 2). An unbounded gap with base dimension exactly 3 was published earlier by JunHong Ong (22 December 2026).

## 1. System Attribution (What Found What)

| System Component / Model / Lane | Contribution | Date (UTC) | Primary Artifact |
|---|---|---|---|
| BIOS × Delirium Research Lab (combinatorics formalization lane) | Constructed zero-import Lean 4.36.0 proof, negative controls, and independent verification scripts | `2026-12-25T18:06:19Z` | `InfiniteFamily6644180.lean` |
| Independent Multi-Kernel Replay Pipeline (Lean 4.36.0 + leanchecker + leanchecker-paranoid + nanoda_bin) | Re-compiled from clean source, exported headline declarations via leanexport, verified 5773 declarations with strict standard axioms only | `2026-12-31T02:30:00Z` | `verification/VERIFICATION_RECEIPT.json` |

## 2. Verification Checks Passed

| Check | Tool / Kernel / Oracle | Verdict | Receipt / Log |
|---|---|---|---|
| Zero-import Lean 4.36.0 compilation (zero sorry/native_decide/ofReduceBool) | lean 4.36.0 | PASS | `verification/lean_compile.log` |
| Independent C++ kernel replay (standard + paranoid) | leanchecker + leanchecker-paranoid | PASS | `verification/VERIFICATION_RECEIPT.json` |
| Independent Rust kernel replay (5773 declarations, unpermitted_axiom_hard_error=true) | nanoda_bin | PASS | `verification/nanoda.log` |

## 3. Primary Artifacts

| Relative Path | Bytes | SHA-256 |
|---|---:|---|
| `CITATION.cff` | `1589` | `3802757b34e6fda9dcc9cd389c5cf7dba7021c8db66f9211271d7b481ad9527d` |
| `GeneratedCerts.lean` | `8754` | `754552afff33ff6c86e9bfcf18221f3f75a6afd9ce38a40dc18c350285672c89` |
| `InfiniteFamily6644180.lean` | `69448` | `6e17f0c5024523b1ede213286c80c5cf3151a2eab956ded64bc127d38b045b78` |
| `LICENSE-CODE` | `1086` | `1646d9ec92e3baeb3180c1ff5ef7d3686f7e8fef757032e5e8afcbd385ffa6c6` |
| `LICENSE-TEXT` | `1013` | `5c0472d813ceb32d6ab3d16eaa9fb0f6aec285d9c918378220f79f9dedb2fdf5` |
| `Proof6644180.lean` | `47364` | `698d3422a67aefae46c88573606ba47d4de8c72af8f8d7281b912d70cdb14e41` |
| `Proof6644180_full.lean` | `56118` | `06ba2e6f33e4c8f837bf64b1285477c7f100c9cfb6c3fdbb79e6086da43a1c90` |
| `README.md` | `4547` | `aeb46ecaa927daac3d08ae2ecc66c1e7f28b1fd5b08587e1592b00b02b13d1a5` |
| `check_axioms_6644180.lean` | `57928` | `77c1cc2bd16c2bb8a8fe32e0b70ed6753cf9c207910e2844695cc98c01197917` |
| `construct_unbounded_gap.py` | `16602` | `59aca95467805e1fec557b3cfafaf3e804e1f8fb9ef672a552480289e4af7460` |
| `gen_lean_certs.py` | `8690` | `83cf60b638d3809f6064fdd812f3780e1fd94f70487d76042983969837f05a42` |
| `lean-toolchain` | `25` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `metric_dim_z3.py` | `8257` | `6d397e4b3bdab040e51ea4077897a24bb08f61278970e19adfdf8e548c093a7c` |
| `neg_6644180.lean` | `1085` | `b6789fb6c0941f4760a600a3e92f3fb1174c5515f2340e22a033791a7590f841` |
| `negative_control.py` | `3782` | `1b65d8a17a942dfbbc478f604464dae64e0d728e32151c0b9c569d9a0c160262` |
| `search_gap2.py` | `6537` | `0af746f50d503983b6f1922ad152da9825e718d7df6d489dabc06cb479ee9481` |
| `solver.rs` | `51471` | `c43c7826a4c896992785a23f646004fcd14a92259411385a28e443b829795497` |
| `test_v3.py` | `4449` | `5f5117674bec3f8d29cac494e2927fb0d9e564b342894f2a18e982005734c170` |
| `verification/VERIFICATION_RECEIPT.json` | `3002` | `1df444f01cf095ef1e5099223a92673a2316c7ca82b5eff2fa7d6b8572ce533b` |
| `verification/lean_compile.log` | `132` | `3490217888fbc2c8537bc5b60a6b66f226cd0047954a16edb260d648b1b80ff9` |
| `verification/nanoda.log` | `5323` | `e9a1203f2dc654c8cb48c19f922cd8ca49db38695eb22743f17ff7eda0323df1` |
| `verify.sh` | `809` | `afa40977f400472bdf83b3f069981fc6572496b2baca5109b1c79bdfce59c4b6` |
| `verify_6644180.py` | `14274` | `1c30fee1158baa9ff2394d5b4d3116af2d2eaa82f773b5511098d82859cb2487` |
| `verify_all_z3.py` | `2865` | `a44489a32f17c99f31333e010b03a02ea3f757a480da6116e0d86edefcd3e4ba` |
| `verify_infinite_family.py` | `3837` | `bd8aa642c5d9f738aac74967505a4f2dd3f3e859765abee069718a6fa213f370` |

## 4. Release & Publication Boundary

Prepared for publication to BIOSxDELIRIUM/records-and-proofs and Software Heritage archival under BIOS × Delirium Research Lab release policy. No Zenodo deposit, no GitHub Release, no third-party PR.
