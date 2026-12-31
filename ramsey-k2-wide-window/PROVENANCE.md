# PROVENANCE — Ramsey Bound R(K_{2,r+1}, K_{2,b+1}) <= r+b+2m+1 for rb=m^2+1 and Exact Values 30, 35

- **Work ID:** `k2_wide_window_ramsey`
- **Location:** `BIOSxDELIRIUM/records-and-proofs/ramsey-k2-wide-window`
- **Discovered / Produced By:** BIOS × Delirium Research Lab
- **Discovery Date (UTC):** `2026-12-28T03:44:00Z`
- **Verified Date (UTC):** `2026-12-28T08:29:00Z`
- **Verification Class:** `lean_dual_kernel`
- **Public Status:** `staged_for_live_release`

46 zero-Mathlib Lean 4.36.0 modules verified by stock leanchecker (--from-export) and Rust nanoda_bin (5,492 declarations, standard axioms only), with 29 positive and 20 negative controls.

## 1. System Attribution (What Found What)

| System Component / Model / Lane | Contribution | Date (UTC) | Primary Artifact |
|---|---|---|---|
| BIOS × Delirium Research Lab (Ramsey formalization lane) | Proved general product upper bound BiRamsey.Ordinary.square_plus_one, exact values 30 and 35, scalar-window characterization, and circulant exclusion across 46 zero-Mathlib Lean 4.36.0 modules | `2026-12-28T08:29:00Z` | `Paint.lean` |

## 2. Verification Checks Passed

| Check | Tool / Kernel / Oracle | Verdict | Receipt / Log |
|---|---|---|---|
| Zero-Mathlib Lean 4.36.0 compilation (46 modules, 455 theorems, 29 pos + 20 neg controls) | lean 4.36.0 + verify.py | PASS | `receipts/summary.log` |
| Stock kernel replay from export | leanchecker --from-export | PASS | `receipts/from-export.log` |
| Independent Rust kernel replay (5,492 declarations, standard axioms only) | nanoda_bin | PASS | `receipts/nanoda-all.log` |

## 3. Primary Artifacts

| Relative Path | Bytes | SHA-256 |
|---|---:|---|
| `ATTRIBUTION.md` | `4235` | `510ccf7d03fd9feb412457496154aa00031234c2b3d2bcacb662718e0d34880c` |
| `Arithmetic.lean` | `1976` | `1efe54f08a017e242c23f9c2c7d11d44b94bdb7d659ea8eafeb5811445d497c3` |
| `Basis.lean` | `8047` | `4f90e67520d1b7e2dfcaf26ae16af0078ba7a87b9cb6193d854bed51d7e0aacc` |
| `Bounds.lean` | `11850` | `04ab36fba667774feffde1a01733c4a91de92a75a7d7b176cc5994d63a31a75b` |
| `Budget.lean` | `4527` | `664d901426fbcd3968a2c04e565bb83c84c5e44da3549cdb2a0b3b39152b339a` |
| `CITATION.cff` | `947` | `2e01e72a810e4cf4ccc26f065ebccf77862c9b0074b8b10e9382f7a054dc7a1f` |
| `Circulant.lean` | `5127` | `82beb6a821c4ccdc1e181dece88a6f1e34fd866e25c53fc98bf0bea6f8cd5112` |
| `Classes.lean` | `7451` | `2149d60faa0ab67e6da76c42892778e8548f2335811b59f27e0953d49a63cd82` |
| `Comparison.lean` | `5855` | `37d84e2c5a6abbf021ef3e7b225cc3d2d8155b1a9f7fc657cf657f2501c01dc3` |
| `Completion.lean` | `6595` | `acd2cbafa1200173a66a1958f71573ccb42ac9ffa61e56c697be49efcde6075d` |
| `Components.lean` | `13723` | `d0408c7506a9644b01651e4de47581d3c48257b14ddd7553f0745e0c77d1eadd` |
| `Core.lean` | `6081` | `01aa9f63048ae44271a981d42454a8a5457b3d820fb32409a3f86f1ff00f4a04` |
| `Coupled.lean` | `2747` | `d05595a6ac28758bc6054bbd034217b2aa6a03ad31fe61e54e19b0875147e1e2` |
| `Critical.lean` | `2162` | `8998be29f17acea9acf91c3b5c669ed9d361c58c3091ec1e1b882b4890d9c993` |
| `Cyclic.lean` | `6048` | `44587fa0c2c057972df59e2c8aa16b4f9fd48b71d6e54f29e838f434d7085522` |
| `Early.lean` | `7124` | `2d9d0f5f087095778329cde41b3561698bd2ff893c597f565ee9f25bba8c9f5d` |
| `Embedding.lean` | `2847` | `47215fe1133cfafb86c2da9e9d89d361522594a0a207332d930048bd9cbe2d28` |
| `EvenRow.lean` | `3109` | `e834be905984f43785133bc3bda56161ba7356ba2872031c41ade1aa4bbd9bee` |
| `Exact.lean` | `4921` | `a159422892f33a39cc015708b1c33d8c0c25a7a9dc49448de7eb7670c9970445` |
| `FinalTrace.lean` | `10398` | `feb8a85efead7a1bc5e279c6c52726aeace1c9ef495bcc79fa64acf84f3b9218` |
| `IntTrace.lean` | `9392` | `c38fb76066ebcc6a98b8fca6b06d59783c2f61333a0ee1d563d1de63958d0912` |
| `Interface.lean` | `4388` | `98bde6653f6602f6e5c757df7d29f6f9d032d3a507d09190e68f0292b0602473` |
| `Kernel.lean` | `3617` | `31d05a80cbd5584024bd985ec6bd328eea774b8357131bf83c1b2cae8827ff7c` |
| `LICENSE-CODE` | `1086` | `1646d9ec92e3baeb3180c1ff5ef7d3686f7e8fef757032e5e8afcbd385ffa6c6` |
| `LICENSE-TEXT` | `1026` | `a3cba36fe5ebb3d8a87972b4502aa9bb2f69b79340bc4e7dac52b0e0454abe6f` |
| `Latin.lean` | `4168` | `68e86f5757e44d9c52232639fd046b80c7981aeb439d00c236c4f8b32638b412` |
| `Linear.lean` | `6261` | `ba448f418166c424b4b1a60e5a1fd2ea7919c1fb956e5c4c972964b4207b3492` |
| `Links.lean` | `6970` | `5a3dd8b24fd25e6748523cc206c2c7341a34edb0992ad3a16d4e24a348bcbfd3` |
| `Lower29.lean` | `4176` | `5374a68847e5dcdf53abbffbde84c1729e5b07deef95bf81ad3821db7e831390` |
| `MATRICES.md` | `3994` | `fe200f972069f66495307c4c964065adab29b8e46ce864396cd3e83401f06b62` |
| `Moments.lean` | `6480` | `9f3e29bd05b58c0c921cff07af93d4a7373f86bb1addbc3ca675a3b28b13a1cd` |
| `Negative.txt` | `1039` | `834aae10c49aed7ca4ef1ab4c44390348ebde637d57f07cb5e1b901e8aef32fc` |
| `PROOF.md` | `13393` | `34b7dfe31b764911189cbc0bef122364745efea8206ef5e683c86e61012e97c3` |
| `PackStats.lean` | `2520` | `1843f5831589050c4f3590a97a610f492150eb0b532dda6bb96394e3c8bd2c6b` |
| `Paint.lean` | `2938` | `8859ab27e76a68d3dd13888e8f040deb46bcbf9333804dea069afa8ca3eea2c5` |
| `Parameters.lean` | `8286` | `d5f9c535c5bf2512e774612945ceb2e8df7219d9f34016dcd144a25a2d6f83b5` |
| `PathRow.lean` | `7220` | `e155349c66a9ac90554c51a0b18f72351e9a79afb6232306ea1a39baef3ae828` |
| `Positive.txt` | `2277` | `4dac55bcdb47053c54575c265097df189c8347d8ddda06afad41c82bfb547e34` |
| `Product.lean` | `3533` | `c6c34d57516bc9122b7b3e7a7784bf16f05111e3ba8e604980f51ff5bffb50f4` |
| `Quotient.lean` | `9256` | `b1028e714be7275a3c3438a6bb22f5b8cc9b4f2a4ab56b01f3bc985075c62c69` |
| `README.md` | `7038` | `5fa831e8a495a7aa10adbc51f24438f1424ec87f89a4c67b26a8f1e994c12300` |
| `RUN_NOTES.md` | `3883` | `895e19afa9e1b2472b4900082bbc1f05c6fc2b670634faa17ed66d065f5d51d8` |
| `Radius.lean` | `4995` | `e29913af18e6ef394f0300abb94788398dea204ea8435239c5b2db7f0482772b` |
| `Rank.lean` | `2354` | `25723d7cf68268a7cebc63bf37fc7b8161849b4bd26973689671f88f2cf16fe4` |
| `Reduction.lean` | `12984` | `c45fda08520b7c48b7e9d71100705e68778a50377eedd0d57995cd9300bce78a` |
| `Results.lean` | `2216` | `795c5f33388076680a5dbbe4d946446594514f2c1e9f03b536f487ff8bd8ac8a` |
| `SHA256SUMS` | `6497` | `15200a8df2b8b40a544b8b638a399ed20df27acda90965e0dd0a36fd8cc5c651` |
| `SUMS.md` | `3510` | `01507a945bd9e26e6470917f32567d7b0a3e3c4892348d8baf4e73d8093ac7ec` |
| `ScalarBand.lean` | `3447` | `14dc7428b3fe47a0bd91de2c2451a86abfb119a71b80f6618430b6c4822b2919` |
| `Seeds.lean` | `745` | `ce70a21cb009b88f115da8bb599c8099cbccabf623205b365be23b0d455dd0d7` |
| `Shift.lean` | `1482` | `9e01e96bc0df3260deb035d4f48128b096518763b8bb44f219e06b90cf260d4d` |
| `Signs.lean` | `10944` | `a267be394e58d5afb25f8a05aa29851c10a369ab58047e4898ea70bc103e31c3` |
| `Sweep.lean` | `4332` | `4d7674b0a15bd49f8f8d0a5df97ec13f9c9c842be3fdebd135dea5f0e6483650` |
| `Tight.lean` | `1359` | `94e3c7fdaf3a10c8d8f424ece15d9681cd278f6849b5f85ab15e1cd8b88b5f0c` |
| `Transport.lean` | `6984` | `21d9882ded7ca7138b5e211b477791d7e8b052cdee2321af24f25211589e4cf7` |
| `Twins.lean` | `4556` | `06f3144ceb7b61673d92455675edc67e431c41c91b89e0ec73b8d877972aefda` |
| `Upper.lean` | `1559` | `a2d3a73b0173a6fdb4bbe0de4146c62de99915ee945c1c76c8ed1f5b346ca124` |
| `Wave.lean` | `5323` | `ab7cd659754f8c7df5d9641947340a4995bf773540e32cf0299f055a8fc963a2` |
| `check_sums.py` | `3210` | `f3cc01b4fd9b3982d138460f38c965476f777861cd7da28cffd34e8daa0c1e11` |
| `check_thresholds.py` | `2536` | `0e74ab9a9a8a9dad47f81e437a18c847ad4e2314b70d4d9767cfaed715d2b62d` |
| `coefficients.py` | `3405` | `4187010f78ae5da580388a9b406c3161053cf70ff38ad51c9dca3daaf6003279` |
| `lean-toolchain` | `25` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `modules.txt` | `363` | `bcf32308d7b91cd54727e521a1cb321b8fd02289f0d915d09cc59485e0b0726f` |
| `receipts/check_sums.log` | `642` | `39b8ac886ee9e23d775f681017ace399de0f46d3fab3aaacea6f5a605e787a15` |
| `receipts/coefficients.log` | `206` | `f0a4f2954dbbd38996f5ce2392482c45ad5f59a8f408822c1877926b6c6b5e9a` |
| `receipts/from-export-rss.log` | `61` | `7de365ede160da4854b8187b4e0547d4d6faa9378a6bf901b3a858ca4a43e26e` |
| `receipts/from-export.log` | `41` | `b4a5a2119e1d34b46527d63317f417c74261b65eeb93f14026389da2519c2ead` |
| `receipts/gate.json` | `190096` | `7fcc6d46617535b9aee1222932268e93765512781a87478d63edcce40f3d23e3` |
| `receipts/initial.log` | `2475` | `29df50639a5df885886eca76e0c9fdb9e71270de84f4794f1621cdab2842a9c1` |
| `receipts/lean.log` | `36252` | `bb7e8e401e3de214db2079117965c277ddfc92a207cbb152454389b3514ae5b8` |
| `receipts/leanchecker.log` | `0` | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `receipts/nanoda-all.log` | `268` | `3f50da6a88e78fa5d1f04b45b4ba5ea3b151b4d61ba386a33083d21ccc664cdd` |
| `receipts/negative.log` | `2350` | `0a78c3c9f652e8c776f0d9cccb8e0708058d75d0293e8788458f28dc7fd1a2b3` |
| `receipts/pairs29.csv` | `4789` | `727992b05f304a6199d1f8e7e9bffe3e0309618acb83b400589b18e3ee858889` |
| `receipts/pairs34.csv` | `6984` | `55574c5598010a3b915e469d7b0a22f663f26a6db1e2a4f8aa2ab5213d594da1` |
| `receipts/positive.log` | `0` | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `receipts/resources.log` | `5566` | `1dacbbf227f689f7476314c10c02b929bc413fdb6bfa28587c38174737ef17f0` |
| `receipts/search34.log` | `160` | `a4bc81959740cc44e22de4d09d8c3fec2f4bed3e19c3ec62f7be7a5f52da880d` |
| `receipts/small-rows.csv` | `9092` | `38f8bac1fb4adde187bc2061806533067015e1fcbb6a2d793fba264f29029042` |
| `receipts/summary.log` | `1644` | `bfaec34c21a3e99ac24ff83c60bb15a1a55c5da265b76d71ec6721b7047b3e93` |
| `receipts/thresholds.log` | `184` | `47b48de57018e28cd7f3fc8405a40a495fe9a2448a6099fa69540a76983960bd` |
| `receipts/version.txt` | `106` | `ec3c7d48b6d993aa1b65e568d2f92a8c3a7309831f7cc90ae93938afb45cfb75` |
| `search34.py` | `2214` | `46d2c63bc24df60ef56c7258ede9b02fe16449e07dc4e94ef37671c14143a487` |
| `verify.py` | `9680` | `86af53ecc3830eda03b71db16563759889cf8aae1bdbecd8b9b60381225df8e6` |

## 4. Release & Publication Boundary

Prepared for publication to BIOSxDELIRIUM/records-and-proofs and Software Heritage archival under BIOS × Delirium Research Lab release policy. No Zenodo deposit, no GitHub Release, no third-party PR.
