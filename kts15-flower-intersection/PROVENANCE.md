# PROVENANCE — KTS(15) Flower Intersection Problem (r = 7): IR*[7] = J[7] \ {22} (Lean 4.36.0 + Certificates)

- **Work ID:** `helium:kts15-flower-intersection-1895860`
- **Location:** `BIOSxDELIRIUM/records-and-proofs/kts15-flower-intersection`
- **Discovered / Produced By:** BIOS × Delirium Research Lab
- **Discovery Date (UTC):** `2026-12-25T12:30:00Z`
- **Verified Date (UTC):** `2026-12-31T02:30:00Z`
- **Verification Class:** `lean_dual_kernel`
- **Public Status:** `staged_for_live_release`

Resolution of the Chang and Lo Faro (2003) flower intersection problem for Kirkman triple systems of order 15 (r = 7), establishing IR*[7] = {0..21, 24, 28} = J[7] \ {22}: zero-import Lean 4.36.0 proofs of universal Steiner trade volume exclusion (k not in {23, 25, 26, 27}), all 24 achievable KTS(15) flower-intersection witnesses and 21 resolution-compatible witnesses, soundness of the k = 22 refutation-tree certificate checker, and 38 kernel-checked T0 refutation certificates, complemented by 1,792 T1 refutation certificates across 17 Lean files and independent Rust/Python verifiers.

## 1. System Attribution (What Found What)

| System Component / Model / Lane | Contribution | Date (UTC) | Primary Artifact |
|---|---|---|---|
| BIOS × Delirium Research Lab (combinatorics formalization lane) | Constructed zero-import Lean 4.36.0 proof, negative controls, and independent verification scripts | `2026-12-25T18:06:19Z` | `Kts15TradeBounds.lean` |
| Independent Multi-Kernel Replay Pipeline (Lean 4.36.0 + leanchecker + leanchecker-paranoid + nanoda_bin) | Re-compiled from clean source, exported headline declarations via leanexport, verified 6191 declarations with strict standard axioms only | `2026-12-31T02:30:00Z` | `verification/VERIFICATION_RECEIPT.json` |

## 2. Verification Checks Passed

| Check | Tool / Kernel / Oracle | Verdict | Receipt / Log |
|---|---|---|---|
| Zero-import Lean 4.36.0 compilation (zero sorry/native_decide/ofReduceBool) | lean 4.36.0 | PASS | `verification/lean_compile.log` |
| Independent C++ kernel replay (standard + paranoid) | leanchecker + leanchecker-paranoid | PASS | `verification/VERIFICATION_RECEIPT.json` |
| Independent Rust kernel replay (6191 declarations, unpermitted_axiom_hard_error=true) | nanoda_bin | PASS | `verification/nanoda.log` |

## 3. Primary Artifacts

| Relative Path | Bytes | SHA-256 |
|---|---:|---|
| `CITATION.cff` | `1151` | `ed4da467c7a13106e6024ca94c304716fbb72be075fce75908c386e8f2477f21` |
| `Kts15K22Sound.lean` | `76650` | `0bf0110b9cb5778ae52f649213061c9cb280c711bb92a1c41dfa08996553be59` |
| `Kts15K22T0.lean` | `167233` | `ff8feff4456ce1dca001aace5249a9ccee9b6036a15af39fe49630e1f02be174` |
| `Kts15K22T0NegCtrl.lean` | `7952` | `0c15ba970db61408fd4f569a79fb4dcc27c0cf3fccf099afd6592a06f6305fb0` |
| `Kts15NegCtrl.lean` | `703` | `88bac6c462bffd75c7824f8d773743f0552c117df12372798f47f732cbe5d4d7` |
| `Kts15TradeBounds.lean` | `32533` | `01bffdfeae382a61b7c109fc1e1e54c3b8795910b13f06aa9aee315fecde0e29` |
| `Kts15Witnesses.lean` | `61567` | `d2ae3493a0bfefca9ffc845a6dffcc49ccf4ab26e541949d1a33a48c9b6c34a5` |
| `LICENSE-CODE` | `1086` | `1646d9ec92e3baeb3180c1ff5ef7d3686f7e8fef757032e5e8afcbd385ffa6c6` |
| `LICENSE-TEXT` | `979` | `5eac7fa593b348daeb853238222524bcf3023dba0940efc1889aa836a8fec79c` |
| `README.md` | `4521` | `2f3093aaba5de10f043ef3e54f13e9896fcac9ff10453560406ba457f2200857` |
| `emit_k22_lean.rs` | `31172` | `0498defaf9c928762c558896c01a455797f88f2be3365538c411c00470f21dca` |
| `emit_k22_t1.rs` | `25812` | `fc0d175b859207cba0f2682a8f4a3a0ab56b0ccc309410005d6bab00ae038c90` |
| `kts15_flower.rs` | `40524` | `3bf8a9bc824dcc9d60ed03c7ca710e1f4599b03880614036445990d9a5132aca` |
| `kts15_results.json` | `51277` | `363a3671a1dc5d05bcc5ef9f59c5d3ed0d3b9278d9e4eb48708a42b39082a55e` |
| `lean-toolchain` | `25` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `neg_ctrl_1895860.lean` | `1577` | `d5a8e6dcd7e65171733db5e0dd6acf79133bb103eab8a15c703a2502d45a657d` |
| `t1_certs/orb00.lean` | `83575` | `983deb50efb42e3dca7c8bb87f25d8575cf7111c8aae554a6ea00a6e3a77341f` |
| `t1_certs/orb01.lean` | `263675` | `576cb8707b9b0b67e492052d13fe896d78715e1aa2c2cc6943f41234ae6f0b86` |
| `t1_certs/orb02.lean` | `93064` | `fcca2442295d1e8b187c3b7fceb9cdfe22c723de0c53886bde012e84414a188c` |
| `t1_certs/orb03.lean` | `62887` | `4bd122d243132558426c11066bb4840a688ecb1519f9dd3df022f5e7be1c685e` |
| `t1_certs/orb04.lean` | `28258` | `fd66502599690abc86ca8c679c397dd958f5a470087cd01e5b559a2fc7b4e0ca` |
| `t1_certs/orb05.lean` | `125982` | `6029b481db7e20a0405b6250ccde93def3b6e1de13f24fd3d1bed44b07490621` |
| `t1_certs/orb06.lean` | `179768` | `451f4e94251dc8fd76d2a7e8d747ca05c29c636c6663073a8a2a9e6e12008a05` |
| `t1_certs/orb07.lean` | `85674` | `e087720c631f445276a3b5dc96b71c14c339bff2b6dafb2bb51251121fd44391` |
| `t1_certs/orb08.lean` | `31914` | `dfed2623fcac125acf8cd0146703404688525de26ed92805b88f928bf5a4e65b` |
| `t1_certs/orb09.lean` | `426183` | `63eb1706bb253286f4f7500f079d3f08b66ce6d19ab1ea990549ee09756f30a5` |
| `t1_certs/orb10.lean` | `256594` | `426260dd33eb6fcc971b98e35f922635f1387a37b09f29369063065e428f0558` |
| `t1_certs/orb11.lean` | `134718` | `fdd9d7b70a151b4eab96022597fd7d925f63206a50e3c66f5299ffd94457adc9` |
| `t1_certs/orb12.lean` | `54663` | `68c387997f8bd2ab816403bfe0cf312fb35347a0b78cedc8514316e329f60563` |
| `t1_certs/orb13.lean` | `299636` | `a899c12003eb64238bbbe2a585302674c66c191fb8bb6b023a76d0ecc3eea7ba` |
| `t1_certs/orb14.lean` | `290274` | `34283ab2fbc6217ac493809f4266e01401951a8e7aedc4e43d176b932c63540e` |
| `t1_certs/orb15.lean` | `213084` | `77b227de737590ad22ee65b2f86c2e0bcea47dbbec3d47e4dc46290ee7b710f6` |
| `t1_certs/orb16.lean` | `42826` | `bf943c0fd555a7ae94299544a99ebae7c0e281302f35520ad73af5069c7060bb` |
| `trade6_flower.rs` | `16202` | `cf9fc31419906df8a76c8e971ce6ce920295719a9c808a550b6d1b0acb91cd44` |
| `trade6_sym.rs` | `11851` | `c180395a96a6e4dfb2a2fb4ec67650261f9cc91ff88faebea6f98d454bb05990` |
| `trade6_up.rs` | `18700` | `f05c652f28c56f847abb16b2dac0b8ea7bac1b584de3029612aec5cacfe779ae` |
| `verification/VERIFICATION_RECEIPT.json` | `7668` | `bb032cfc8b8e3bf62da1dff11c8450cbaa0ddeae343a6ba1fe6b6d70798dc0a5` |
| `verification/lean_compile.log` | `808` | `e07b80db4cf1660d2ddba82ee22702766495600d3291f30798d8f006661c1767` |
| `verification/nanoda.log` | `68603` | `097c89684389d0bb60f3bf5832bdaadbe4ed3231bd5b894fd6005dec09a3e647` |
| `verify.sh` | `929` | `10d30b819b79c1a7f66a1846f72df5ff344bdf20fb324b12dac16c0bf3f596e6` |
| `verify_1895860.py` | `32817` | `5209df029355bc491d2c430ab9d5b5a5bcfac7e6380c877b124eff57744b4cd7` |
| `verify_k22_all.py` | `8835` | `6c85159b6b728f214e5526369afb850221d65e895110cef72097f05d5f2c7e21` |
| `verify_kts15.py` | `4802` | `572d1e714035910b961713539703f842c56d50010223fad4f6cfb83551181397` |

## 4. Release & Publication Boundary

Prepared for publication to BIOSxDELIRIUM/records-and-proofs and Software Heritage archival under BIOS × Delirium Research Lab release policy. No Zenodo deposit, no GitHub Release, no third-party PR.
