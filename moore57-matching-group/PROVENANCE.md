# PROVENANCE: No small group can build the missing Moore graph

- **Work ID:** `moore57-matching-group`
- **Discovered / Produced By:** BIOS × Delirium Research Lab, AI-assisted (GPT-6.3 Astra and Claude Opus 5.6)
- **Discovery Date (UTC):** `2027-01-01T06:27:35Z`
- **Verified Date (UTC):** `2027-01-01T07:35:05Z`
- **Verification Class:** `formal_plus_computation`
- **Public Status:** `published: 2027-01-01`

The packet proves restrictions on every Moore graph of degree 57. It does not decide whether such a graph exists. No claim of priority is made.

## 1. System Attribution (What Found What)

| Component | Contribution | Date (UTC) | Artifact |
|---|---|---|---|
| GPT-6.3 Astra | Lemma 2, Proposition 3, reduction to the groups on hyperovals, Theorem 6 | 2027-01-01 | `matchings-moore57.typ` |
| Claude Opus 5.6 | check of these proofs, Theorem 4 (reduction to two classes, complete search), Theorem 5, programs in `check`, text | 2027-01-01 | this folder |
| GPT-6.3 Astra, two separate runs | Theorem 7 for 55 and for 54 branches | 2027-01-01 | `matchings-moore57.typ` |
| GPT-6.3 Astra, separate blind run | second program for Theorem 4 | 2027-01-01 | `check/second` |
| GPT-6.3 Astra, separate run | Lean 4 formalisation of Lemma 2 and Proposition 3 | 2027-01-01 | `lean/Primitive.lean` |

## 2. Verification Checks Passed

| Check | Tool | Verdict |
|---|---|---|
| Lemma 2 (`dimension_57`) and Proposition 3 for degrees 3, 7, 57 (`primitive`) | Lean 4.36.0, Mathlib `fc4f59e577fe` | compiled, axioms `propext`, `Classical.choice`, `Quot.sound` |
| The same proofs | leanchecker 4.36.0; nanoda 0.4.17 (independent kernel) | no errors, 17914 declarations |
| Groups between PSL(3,4) and its normaliser | `check/hyperovals.py` | orders 20160, 40320 (three groups), 80640; orbits 1, 10, 45 |
| Theorem 4, complete search, both orders of the classes | `check/sharply_transitive.cpp`, `data/search_order_*.log` | no sharply transitive set |
| Theorem 4, second program written without access to the first | 253387766 nodes, no sharply transitive set |
| Positive controls of the search | the same program on two other groups | sets found |
| Lemma 1, equations of Section 5, matching groups in degrees 3 and 7 | `check/known_graphs.py` | confirmed at all vertices |
| Arithmetic of Proposition 3 and Theorems 6 and 7 | `check/fewer_branches.py` | confirmed |
| Everything except Lean and the complete search in one run | `python3 verify_packet.py` | PACKET VERIFIED |
| Blind review | GPT-6.3 Astra, separate session | accepted in the first round, no blocking points; both complete searches replayed |

## 3. Primary Artifacts

| Path | Bytes | SHA-256 |
|---|---:|---|
| `CITATION.cff` | `1198` | `465262fb22016d16e9396a4a62088923538b8bfb19b62a4669b71aa137f856f7` |
| `LICENSE-CODE` | `1086` | `b21bfeda8dbf771eb46b3fd19cd8eb3ae2106e5a0fc4f283e3705a0ddf06cc5d` |
| `LICENSE-TEXT` | `601` | `1880f56c4877d048f421836ec1a4625164175719f2feec73e38bd74c405b5a78` |
| `Matchings-in-a-Moore-Graph-of-Degree-57.pdf` | `276148` | `c80707ea775a148a1d93e260d63ff69ac964e5a597b82ac4bc6cf759fb5ec1bf` |
| `README.md` | `3833` | `49c5c256b594755f1a4d1c820b6e6f88e88f7d3895a1f295ff6be7e6e8889ee4` |
| `RU.md` | `3457` | `4e3b4951948785fe722363ad7020c14b1400c91b679b2e38434d640ca454879d` |
| `check/fewer_branches.py` | `2575` | `342fdffc3226d28079dcc101af3190047f2eb49f87183c7639db8af3f631f19e` |
| `check/hyperovals.py` | `4954` | `13152136713324701e2df21c756117c5923804df2aac7de901e1e7f15aae385d` |
| `check/known_graphs.py` | `3505` | `5394051ee62220bf521a03f957fc61d78999df7ed64146069a7d96d070ef174c` |
| `check/second/build.py` | `5615` | `263b84d55a93dfed4d2dab5edea1bb95e643babcd0e680293c6664151a113706` |
| `check/second/search.cpp` | `9959` | `c80315370e459b794f1dc368f15951e0a04bbf43321d99832a7a728a894feaaa` |
| `check/second/tests.py` | `3979` | `f60ff948eeeae5115fec685238fcfc2e58a866bbb8d5bc886ca6ad1d2f3cbc37` |
| `check/sharply_transitive.cpp` | `11489` | `5e4dd7b5b5e23e08c503bb97acf9280e61fce253ffd31b6a0dd7e335f7bd48fa` |
| `data/control_agl8_agl7.txt` | `950` | `3e2be3c1157ce9d3e82705b64baeed19d042ddc99578496b24ad9ab9a8ae6285` |
| `data/control_pgl7_agl7.txt` | `792` | `5eb98bd099ec106596a153e3b4b96a3bcf5740f87d28b341c03fa9bc11cecab0` |
| `data/generators.txt` | `2215` | `9c7ae87f0a5f543daf402bf603fb9bcd3a9e49288e45f100f5bd1d7315562084` |
| `data/search_order_1.log` | `634` | `f7b8cf026011a7c5c597bc20c9ad8611ef7e1fc84102420f77666dd5e5b65209` |
| `data/search_order_2.log` | `624` | `fd3585c8965bdfb810774a152d65bf9bf976e7a1c479f006eb0b2afb2f321bb5` |
| `data/second_search_summary.txt` | `460` | `5642a12e1e61a5e5d6268b1b99cb408c5308da5316487bc496405192a3414ee6` |
| `lean/Primitive.lean` | `23653` | `2d912588c2a5fcf802d47a2f471caf7724b14efdf41c8eb16cf754c36b8537e2` |
| `lean/Primitive.log` | `733` | `ada841aa0b610fb4252ed0ce0ad0d8737053bedc30b4239307f68bb64f75700a` |
| `lean/Primitive.nanoda.log` | `2061` | `2d6296628a2e1980beedb854d432c93f88488c45581bedeac124772c2b81aaf1` |
| `matchings-moore57.typ` | `30583` | `72eaafe2233aa18a296bd259678706e377b6c27fdc5c54ee73bd232824910888` |
| `verify_packet.py` | `4460` | `7cf110c955af934ceaa652a73a1f3aa0aeef4689963a6619d55d6daf7847687e` |

## 4. Release & Publication Boundary

Everything in this folder is meant for publication.
