# PROVENANCE — Eleven Ramsey Tests for the Missing Moore Graph of Degree 57 and Quadratic-Threshold Ramsey Bounds

- **Work ID:** `moore57_next_ramsey_covers`
- **Location:** `BIOSxDELIRIUM/records-and-proofs/moore57-next`
- **Discovered / Produced By:** BIOS × Delirium Research Lab
- **Discovery Date (UTC):** `2026-12-30T23:38:00Z`
- **Verified Date (UTC):** `2026-12-31T03:24:00Z`
- **Verification Class:** `lean_dual_kernel`
- **Public Status:** `staged_for_live_release`

Self-contained Eleven-Ramsey-Tests packet: 11 R(C_4, K_{m,n})=3251 equivalences for the missing degree-57 Moore graph (m=3..13), quantitative 15,120-subset rigidity at (13, 2581), Baer-subplane simultaneous equalities, and quadratic full-plane threshold q >= 2m^2 - 1 (78 Lean 4.36.0 modules, 57 theorems, 32,840 nanoda declarations, 20 mutated negative controls, 114,308,528 witness pair checks).

## 1. System Attribution (What Found What)

| System Component / Model / Lane | Contribution | Date (UTC) | Primary Artifact |
|---|---|---|---|
| BIOS × Delirium Research Lab (Ramsey & Moore-57 formal lane) | Formalized 78 Lean 4.36.0 modules (57 theorems), generated 11 compressed lower-bound witness graphs, and wrote working paper Eleven-Ramsey-Tests.pdf | `2026-12-30T23:38:00Z` | `code/Full.lean` |
| Independent Multi-Kernel & Packet Replay (Lean 4.36.0 + nanoda_bin + verify_packet.py) | Verified 32,840 kernel declarations with standard axioms only, 20/20 mutated negative controls rejected, and 132/132 manifest SHA-256 + 114,308,528 pair checks | `2026-12-31T03:24:00Z` | `checks/final/Full.receipt.json` |

## 2. Verification Checks Passed

| Check | Tool / Kernel / Oracle | Verdict | Receipt / Log |
|---|---|---|---|
| Clean Lean 4.36.0 + Mathlib build (78 modules, 57 theorems, standard axioms only) | lean 4.36.0 | PASS | `checks/final/audit.json` |
| Independent Rust kernel replay (32,840 declarations, 0 errors) | leanexport + nanoda_bin | PASS | `checks/final/Full.receipt.json` |
| 20/20 mutated negative controls rejected | lean 4.36.0 (Negative.lean + ExtraNegative.lean) | PASS (20/20 rejected) | `checks/final/Negative.log` |
| Packet SHA-256 manifest (132 files) & 11 witness graphs (114,308,528 pair checks) | python3 verify_packet.py | PASS | `checks/witnesses.json` |

## 3. Primary Artifacts

| Relative Path | Bytes | SHA-256 |
|---|---:|---|
| `README.md` | `5914` | `5a09f0080e36161bc587e3d618a02b4b612d642d7c89e18eca6419180175d778` |
| `RU.md` | `6101` | `82f6bf978606abd38112ddd14105d5b4f86f7a8ba049d18f402261c97ffae4ce` |
| `Eleven-Ramsey-Tests.pdf` | `257207` | `89d16de85144febc25dc486e09c2c58704fe679d9669dc63c875d3397fe68d9c` |
| `eleven.typ` | `23601` | `4a3d9f62ee69fbade5340792e1d61f46ef1d5bc319b311ce59892a6711a3944a` |
| `CITATION.cff` | `1060` | `da00ffbd298eca51ce5c693f4b6953da757568592c0abd55157ea74f9688ad5b` |
| `LICENSE-CODE` | `1086` | `1646d9ec92e3baeb3180c1ff5ef7d3686f7e8fef757032e5e8afcbd385ffa6c6` |
| `LICENSE-TEXT` | `1090` | `fb6982fb96df65c4720c0faa3fae98f3615ba3aa390d2dabdbf298a1a93c85c5` |
| `SHA256SUMS` | `11881` | `3b6acb6a6aba623481e86de8623c3472971f9b9161fda31df817912507d75bb5` |
| `verify_packet.py` | `2758` | `765390314defd0d9fde38366b5ab142e2ff04e9b5f2e39ebce873ced5131b972` |
| `witnesses.py` | `4055` | `b2c15e2c97d7df2e6c88e458050d344f7f1d5546a47a007e08e7e883a6ce05c6` |
| `checks/final/Full.receipt.json` | `1887` | `b027f6e2ad9f0867e636d0038a5c9fd0546db1423378a670878fa66904856e56` |
| `checks/final/audit.json` | `13314` | `1b03f3e1c429b8744229949b22e55801653b567ac6cfda9f5dc96058acae4817` |
| `checks/witnesses.json` | `4337` | `852ed34a6ba7c8e91ce442ee3476b1d210dd260415eadd96eb10262a8045044d` |
| `code/Full.lean` | `335` | `ea02661ce57e4a0eb371f1625a01d400749e2a7d37159f1310dfff7646d86eaa` |
| `code/Results.lean` | `1617` | `e653ba10d590666f14f69997b805335e370b392a93d15a9eba60ad2fed92979f` |
| `code/TenTests.lean` | `6000` | `19f4fe6438a806da02bb59f7bdfdc6423f1f473829f499ae633f39d28de28f2e` |
| `code/Thirteen.lean` | `5165` | `edf85853c5c24bb754f1f16841b9eadd66832de25914284af5f4a94f6cab2591` |
| `code/RigidMultiplicity.lean` | `6781` | `c3726b95fae49326b6b2615e984f40ee6709fca51ff6dfd83b28421914316855` |
| `code/SharpE.lean` | `2728` | `9b7e872660e5e679cdb806f33c3d7b303ce89af9fc0cb7923ef3bb5d8863b347` |

## 4. Release & Publication Boundary

Prepared for publication to BIOSxDELIRIUM/records-and-proofs and Software Heritage archival under BIOS × Delirium Research Lab release policy. Whether the degree-57 Moore graph exists remains open; no priority claim is made; no Zenodo deposit, no GitHub Release, no third-party PR.
