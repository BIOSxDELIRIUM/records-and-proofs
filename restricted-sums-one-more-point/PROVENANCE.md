# PROVENANCE: A subgroup and one more point

- **Work ID:** `restricted-sums-one-more-point`
- **Discovered / Produced By:** BIOS × Delirium Research Lab, AI-assisted (Claude Opus 5.6, Claude Opus 5.5 and GPT-6.3 Astra)
- **Discovery Date (UTC):** `2027-01-01T13:15:00Z`
- **Verified Date (UTC):** `2027-01-01T15:51:49Z`
- **Verification Class:** `written_proof_model_reviewed`
- **Public Status:** `published: 2027-01-01`

The packet proves a sharp lower bound for the number of sums of h >= 3 distinct elements of a set with m >= h+4 elements in any abelian group (the only exception is m = 8, h = 4), and describes equality for m >= 17, m >= 4h-5. It answers Problems D.88, D.89 and D.94 of Bajnok's book Additive Combinatorics: A Menu of Research Problems. No claim of priority is made.

## 1. System Attribution (What Found What)

| Component | Contribution | Date (UTC) | Artifact |
|---|---|---|---|
| GPT-6.3 Astra | a first bound 2m - C(h) with slope 2 for all sets, and the answers to Problems D.88 and D.89 | 2027-01-01 | no file in this folder |
| Claude Opus 5.5 | the sharp constants 2 and 3, a proof for m >= 105 h^2 + 250 h with a theorem of Grynkiewicz, large searches for counterexamples | 2027-01-01 | no file in this folder |
| Claude Opus 5.6 | the proof in this note for all m >= h + 4 and the description of equality, the text, the programs | 2027-01-01 | this folder |

## 2. Verification Checks Passed

| Check | Tool | Verdict |
|---|---|---|
| The finite part of Section 9 for eight pairs (m, h), all abelian groups of orders m through 32, 27, 29, 31 and 32 for m = 10, 11, 12, 13 and 14 respectively | `check/gap.cpp` | all sets with at most 2m - 3 sums give full cosets |
| Numerical facts of Sections 4 to 8 for many m and h, the convexity in Lemma 4, the examples of Section 1 | `check/bound.py` | as stated |
| Lemma 2, the bounds for U and v in Sections 4, 5 and 6, Theorem 1 and the description of equality for all 199152 sets that contain 0 in the groups of order from 5 to 16 | `check/bound.py` | no violation |
| Lemma 1 for all sets in the groups of order at most 9, Lemma 3 for the orders from 8 to 16 | `check/bound.py` | as stated |
| Theorem 1 and the description of equality for all sets in the groups of order from 5 to 32, a separate program that the proof does not need | `check/small.cpp` | 17482648048 sets that contain 0; the bound holds, the description of equality holds except for m = 8, h = 4 |
| The hashes, `check/bound.py` and `check/gap.cpp` in one run | `python3 verify_packet.py` | PACKET VERIFIED |
| Model review | GPT-6.3 Astra, blind, several rounds; final wording by a separate Claude Opus 5.5 reader | the complete theorem and all lemmas confirmed, the finite part replayed with independent programs; wording of the summaries corrected as requested |

## 3. Primary Artifacts

| Path | Bytes | SHA-256 |
|---|---:|---|
| `CITATION.cff` | `1508` | `efbf304489a5e032bd45a8915bb5dc329f344bf184676dd2e5ee74127fab0131` |
| `LICENSE-CODE` | `1086` | `b21bfeda8dbf771eb46b3fd19cd8eb3ae2106e5a0fc4f283e3705a0ddf06cc5d` |
| `LICENSE-TEXT` | `518` | `50ea9d38ace526d4bf269aae7bfc628ed8507990330c162e2f28ff031687d414` |
| `One-More-Point.pdf` | `537297` | `189a2905e3501a5f413f2a782fe9460f3160d8697180e6357425db94103713d8` |
| `README.md` | `3516` | `a2da2bc519d7510db7ea7f411af3550c86845284e201575fa2502be0dc0030ff` |
| `RU.md` | `5923` | `19a62bca2c0ed86737cfd120a5e8b4b31ba956305052332ac4b35b13e5d16bc8` |
| `check/bound.py` | `10364` | `b1fac700ee4da2d3ff2a484f47205576fd2212f53419d621c1c58c8514b94fcc` |
| `check/gap.cpp` | `3080` | `6d17be0250c9b7e29b68226d50983dad883735bdf31a6154f02328b560957b13` |
| `check/small.cpp` | `5315` | `851868c36542622732a0036e13cb108130a29e3343d45be8577a0157c4df6258` |
| `one-more-point.typ` | `41126` | `85d92c64cc12a8c4fcab759fb414bea631694820e58d2750c05303f1b3a17d56` |
| `verify_packet.py` | `1678` | `e2a1964e2c00b0b90cf9465d185342a7666ee430e0c17c1899b62481678ca7c3` |

## 4. Release & Publication Boundary

Everything in this folder is meant for publication.
