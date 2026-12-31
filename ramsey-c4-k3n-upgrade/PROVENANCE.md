# PROVENANCE — R(C4, K_{3,n}) Parity-Free Endpoint Theorem & Moore-Graph 1-Edge Completion

- **Work ID:** `ramsey_moore_20261226`
- **Location:** `BIOSxDELIRIUM/records-and-proofs/ramsey-c4-k3n-upgrade`
- **Discovered / Produced By:** BIOS × Delirium Research Lab
- **Discovery Date (UTC):** `2026-12-26T12:00:00Z`
- **Verified Date (UTC):** `2026-12-26T19:53:00Z`
- **Verification Class:** `lean_dual_kernel`
- **Public Status:** `staged_for_live_release`

22 Lean 4.36.0 upgrade modules removing the p-even parity restriction and proving 1-edge Moore completion and edge-deficit forced gaps, independently checked by nanoda_bin across 31,687 / 31,535 / 21,957 declarations.

## 1. System Attribution (What Found What)

| System Component / Model / Lane | Contribution | Date (UTC) | Primary Artifact |
|---|---|---|---|
| BIOS × Delirium Research Lab (Ramsey-Moore formalization lane) | Formalized parity-free endpoint_regular_iff, no_excess_one_of_five, good_iff_moore_minus_at_most_one_edge, double_moore_57, and MooreRepair.forced_gap | `2026-12-26T19:53:00Z` | `source/RamseyEndpoint.lean` |

## 2. Verification Checks Passed

| Check | Tool / Kernel / Oracle | Verdict | Receipt / Log |
|---|---|---|---|
| Independent Rust kernel replay — main & second Moore theorems (31,687 decls) | nanoda_bin | PASS | `verification/nanoda-main.log` |
| Independent Rust kernel replay — parity-free endpoint & excess-1 (31,535 decls) | nanoda_bin | PASS | `verification/nanoda-first.log` |
| Independent Rust kernel replay — MooreRepair edge-deficit gap (21,957 decls) | nanoda_bin | PASS | `verification/nanoda-repair.log` |

## 3. Primary Artifacts

| Relative Path | Bytes | SHA-256 |
|---|---:|---|
| `CITATION.cff` | `911` | `385e03e05f338ddb87ea196596689503c09ffe3e9c83c8a9951076dc1ec3fc97` |
| `LICENSE-CODE` | `1086` | `1646d9ec92e3baeb3180c1ff5ef7d3686f7e8fef757032e5e8afcbd385ffa6c6` |
| `LICENSE-TEXT` | `960` | `fab2fbf97a28406c1f1c6e08a26a44a0f54fcefe57c29b94b12cc82edf8aea10` |
| `README.md` | `4362` | `589172f07c7134a8c76abf923fab2f8939c552fc35512e8a3aa9575c3911dbae` |
| `lean-toolchain` | `25` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `repair/moore.py` | `5451` | `00218d207234b038681b8afcdef3cec859f2e27b791eeeeb70572356758b7c9e` |
| `repair/test_repair.py` | `4455` | `67519ddce5145fd805a440a61883dc104499df3b993da3a2deb93fd0069ba80a` |
| `repair/tests/hs-three.json` | `1681` | `2559a8b0562b235903a5d44667701170f9e9568d175df941a7d99d7e41d91847` |
| `repair/tests/k3.g6` | `1030` | `3df2b5aad356e68702a0fbca109b27050a4a7c624eab5b9c685602c5085ac876` |
| `repair/tests/k4.g6` | `7925` | `9f7388d37197c028d31fa2fd6287ad26603e580bc759280e8c79aff00f90073e` |
| `source/RamseyC4K3_MooreValues.lean` | `12325` | `d129f9cb7900506bd45eac7f6df5eb9a861ec491cfde90b55a4c6d35848542d5` |
| `source/RamseyC4K3_Sharp.lean` | `12315` | `bd501a0e02f64fb4b883159e352fbe40ec7f3cddb6ff92d951f52de47b81e56a` |
| `source/RamseyC4K3_UpperRegular.lean` | `13761` | `eb7974869b294b92ffdb59440611c4a4cc10c016bb239972ea8cf1feeb356e37` |
| `source/RamseyDeficit.lean` | `6904` | `d72b1b484b4b180af1387a77a0b7d2833d943c659f29766a3576a1f65249145e` |
| `source/RamseyDeficitBase.lean` | `8381` | `d8e7aadf453675bf3bc67bbf7da762b842e2886c5da16555c9e6d67fe29e8576` |
| `source/RamseyDeficitFill.lean` | `5569` | `9de373a88b5d57e4aa5cb964457a8303d3677e517f8245bb3942c6c3b565f640` |
| `source/RamseyEndpoint.lean` | `2512` | `3e06b543261ee47ffc3365182f22eef2c94bc9c0a770392cde0d3a44a207df33` |
| `source/RamseyExamples.lean` | `1317` | `f4146166ebea5385474f35bacc3d2188055a2708e34d8c938c59bcc90dfb3720` |
| `source/RamseyExcessBounds.lean` | `1916` | `382b130eea8d15907694b5bc1a99d6062798619167c61f3dffd0cce820741c03` |
| `source/RamseyExcessOne.lean` | `15236` | `e7fbacde6d2a0a234f44474ce60655f05609942bc55cfb65b1a2b39db8d6b834` |
| `source/RamseyFirstFamily.lean` | `4366` | `a8a5ab61b538603bb76e8a439f68ffe8e6e626d2d128bd1285d47c39fcda0fb7` |
| `source/RamseyLab.lean` | `1378` | `f94b0195165a561b4cb6542ae0700fb232b13c8c2ecef24a90060d86bd2fe8ad` |
| `source/RamseyNearBounds.lean` | `17026` | `7351a9e62a1a449f5b0883cddea38662ef7502f34b2eb1066a42d7ffb3802574` |
| `source/RamseyNearComplete.lean` | `8201` | `71cb39853b09cca44cee2ff95a9117770245cea2ef664338843c9bc787eef63c` |
| `source/RamseyNearFar.lean` | `8241` | `a39434e205c7e7b67419ef79699b040f44b167eae5b140e89b1d2930af3f60b7` |
| `source/RamseyNearHigh.lean` | `11532` | `f2ffcdd7306ebcad2166e12e46275c3d502861bff49a34db65f20916dfa02626` |
| `source/RamseyNearTriangles.lean` | `8575` | `92b0bf437088754530d51a1fb4500ed78676fcc89fd86666673d6d267143f273` |
| `source/RamseyNewFamily.lean` | `3270` | `aa9a139f20a828d61fcb38af55dfa359f205e05b19511af532957bba3336a347` |
| `source/RamseyPolarStrip.lean` | `11312` | `73434ba139ebd9a63e8d3d3887a67295e9a68f42d03a0dba4313112f650f0035` |
| `source/RamseySecondGraph.lean` | `2974` | `1a0e0bf292477846df487b0d629ee04e13f63d7de3c370f02fde909675f70211` |
| `source/RamseySecondMoore.lean` | `6073` | `84b4f6ae10ba3763f3eece1deca15db615dbd00a3c26d8f13bdeff187dd2b185` |
| `source/RamseyWitness14.lean` | `6422` | `a26a1e307709e8bab440200473179d3d8d0bb53315f8250e64d57293e75268f5` |
| `verification/nanoda-first.log` | `981` | `959a31a80023cb173d25c9c5262edad7ba75fd47a37574340e726e63ea5673bd` |
| `verification/nanoda-main.log` | `980` | `3bea1b618aecbb25823de621b9145d74b2d2e21047a2b08f03b79f54712e954f` |
| `verification/nanoda-repair.log` | `985` | `64e3620a5ef21591d83bd98fdef396e853097247dc68980f69e802c8a9b4c3e4` |

## 4. Release & Publication Boundary

Prepared for publication to BIOSxDELIRIUM/records-and-proofs and Software Heritage archival under BIOS × Delirium Research Lab release policy. No Zenodo deposit, no GitHub Release, no third-party PR.
