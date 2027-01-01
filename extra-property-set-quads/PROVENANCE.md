# PROVENANCE: An extra property costs a card

- **Work ID:** `extra-property-set-quads`
- **Discovered / Produced By:** BIOS × Delirium Research Lab, AI-assisted (GPT-6.3 Astra and Claude Opus 5.6)
- **Discovery Date (UTC):** `2027-01-01T07:50:00Z`
- **Verified Date (UTC):** `2027-01-01T10:00:55Z`
- **Verification Class:** `formal_plus_computation`
- **Public Status:** `published: 2027-01-01`

The packet proves that n points in more than the smallest possible dimension have at most as many lines (over the field with three elements) or quads (over the field with two elements) as the best set of n - 1 points. For quads this is Conjecture 6 of Byrapuram et al., arXiv:2310.09695. No claim of priority is made.

## 1. System Attribution (What Found What)

| Component | Contribution | Date (UTC) | Artifact |
|---|---|---|---|
| GPT-6.3 Astra | proof of Theorem 1 for p = 2 and p = 3 | 2027-01-01 | `extra-property.typ` |
| Claude Opus 5.6 | the question, line-by-line check, shorter proof for p = 3, Corollary 2, programs in `check` | 2027-01-01 | this folder |
| GPT-6.3 Astra | Lean 4 formalisation of Theorem 1 and Corollary 2 | 2027-01-01 | `lean/Quads.lean`, `lean/SharpLoss.lean` |

## 2. Verification Checks Passed

| Check | Tool | Verdict |
|---|---|---|
| Theorem 1 and Corollary 2 for p = 2, Theorem 1 for p = 3 | Lean 4.36.0, Mathlib `fc4f59e577fe` | compiled, axioms `propext`, `Classical.choice`, `Quot.sound` |
| The same proofs | leanchecker 4.36.0; nanoda 0.4.17 (independent kernel) | no errors, 19786 and 20149 declarations |
| Theorem 1 for 4 to 9 points in dimension 3 (p = 3) | `check/spanning.cpp` | all 2^27 subsets |
| Finite part of the proof, 4 to 27 points (p = 3) | `check/constants.py` | no exception |
| Theorem 1, Lemma 3 and Corollary 2 in dimension 4 (p = 2) | `check/quads.py` | all 65536 subsets |
| Table of Byrapuram et al. for 0 to 63 cards | `check/quads.py` | all values agree |
| Everything in one run | `python3 verify_packet.py` | PACKET VERIFIED |
| Blind review of the proof | GPT-6.3 Astra, separate session | all steps confirmed independently, no error in the mathematics; formal statements compared with the text, both files compiled again and checked with nanoda by the reviewer |

## 3. Primary Artifacts

| Path | Bytes | SHA-256 |
|---|---:|---|
| `An-Extra-Property-Costs-a-Card.pdf` | `205333` | `1a7ced9124ee74bd9827123c886daaddd0ed9f42338c29d941f7079a50d34ff4` |
| `CITATION.cff` | `1121` | `72f3ff89598217629bd518d7844ce50a2fa6f0b58f7fec620230627e8d671218` |
| `LICENSE-CODE` | `1086` | `b21bfeda8dbf771eb46b3fd19cd8eb3ae2106e5a0fc4f283e3705a0ddf06cc5d` |
| `LICENSE-TEXT` | `566` | `e4be73cfefbabeb96b1bdc39e357e97ebd43326903cf36a408b7a9e9d9ac619b` |
| `README.md` | `4362` | `7497b960c3a55cb52046bf629dfb9f1ad3cf374976233fc000b61aa5c60583ee` |
| `RU.md` | `3153` | `fc44903365795fb7e75123ee159cb81a984f2ecbc49424f4286d04a580f94629` |
| `check/constants.py` | `2630` | `643cd94aa7a71125fd820b66dee540d85a4c06a98f01a0405488914040881230` |
| `check/quads.py` | `3140` | `8591bbee2dccb29c5b844384409591bc64c80260f8da93f665823cdbcc19b805` |
| `check/spanning.cpp` | `2036` | `897998235a97ec65de10ec7c212347dd1323548dd1e6485e3cd0681d6aa46781` |
| `extra-property.typ` | `17220` | `4ddd1d5cae66a279f3cc7faeee872bd08e282c7bb5c3d568c19085aa32265ccb` |
| `lean/Quads.lean` | `44318` | `f7fb2b4bf26ea3d5c3cdeb9da329939c8eac9d963ca0b5176cd6461df4675651` |
| `lean/Quads.log` | `329` | `04456aaeba27003bd44ed61458c029072be02366cb7f3c360d9154385d27b0b7` |
| `lean/Quads.nanoda.log` | `1814` | `4a835764e8f3befea1671663a25e7971d3d548a954933bd14933e7418a30ddd1` |
| `lean/SharpLoss.lean` | `70316` | `05f5eb1fbf96714e2fe315d8752d26ee465d259cf8592fb443db1e9c8db114d2` |
| `lean/SharpLoss.log` | `338` | `b0cf29f76db8e8664d93a23cab017ab3117095dee99912c4f3ffc26534713360` |
| `lean/SharpLoss.nanoda.log` | `837` | `600f410cf5988ed282e148bc105be575362d6ccf89f68ae59ded15e5ca1ec810` |
| `verify_packet.py` | `2222` | `e5c6e21c73b4530d0e19cb7676fa1744d9ffc1cbc8d69d5db1b6fa9b8fac22e5` |

## 4. Release & Publication Boundary

Everything in this folder is meant for publication.
