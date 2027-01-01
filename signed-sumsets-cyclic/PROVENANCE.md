# PROVENANCE: Eight instead of nine

- **Work ID:** `signed-sumsets-cyclic`
- **Discovered / Produced By:** BIOS × Delirium Research Lab, AI-assisted (GPT-6.3 Astra and Claude Opus 5.6)
- **Discovery Date (UTC):** `2027-01-01T08:25:00Z`
- **Verified Date (UTC):** `2027-01-01T09:41:32Z`
- **Verification Class:** `written_proof_model_reviewed`
- **Public Status:** `published: 2027-01-01`

The packet determines the minimum size of signed sumsets with at most s terms in all cyclic groups and disproves Conjecture D.38 of Matzke in B. Bajnok, Additive Combinatorics: A Menu of Research Problems (arXiv:1705.07444). No claim of priority is made.

## 1. System Attribution (What Found What)

| Component | Contribution | Date (UTC) | Artifact |
|---|---|---|---|
| GPT-6.3 Astra | choice of the problem, counterexample, Theorem 1 and its proof, description of the best sets | 2027-01-01 | `signed-sums.typ` |
| Claude Opus 5.6 | comparison with the text of the book, line-by-line check of the proof, this presentation, program in `check` | 2027-01-01 | this folder |

## 2. Verification Checks Passed

| Check | Tool | Verdict |
|---|---|---|
| Smallest number of sums for n <= 16, s <= 4 from all sets | `check/signed_sums.py` | 544 values agree |
| The same for n <= 30, s <= 6 from all symmetric sets | `check/signed_sums.py` | 2790 values agree |
| All sets of four residues modulo 22 | `check/signed_sums.py` | 7315 sets, minimum 8 |
| Everything in one run | `python3 verify_packet.py` | PACKET VERIFIED |
| Blind review of the whole packet | GPT-6.3 Astra, separate session | all steps confirmed independently, no error in the mathematics; all remarks are included in this version |

## 3. Primary Artifacts

| Path | Bytes | SHA-256 |
|---|---:|---|
| `CITATION.cff` | `1054` | `29eff719b71faba101d1c58b5eb2f6adb2252e37f52695398c950636ef634dff` |
| `Eight-Instead-of-Nine.pdf` | `128615` | `83a81fd0ebe7650f9ce1fb89f540568bdea2281878a0b152947918405fc25806` |
| `LICENSE-CODE` | `1086` | `b21bfeda8dbf771eb46b3fd19cd8eb3ae2106e5a0fc4f283e3705a0ddf06cc5d` |
| `LICENSE-TEXT` | `522` | `5badb4b5dcbaa12ba97f9a0666117c354181a2c15704b8b292f7c598d4237d5e` |
| `README.md` | `1973` | `b2eaf97e0980f4c33be978bad64f7d3186379a056010f1fd5a932fd7c90ad749` |
| `RU.md` | `2654` | `95cd04935c47bcbd26320d74cb8f4b88aa920a68de4a52b05f0e0269e02cc142` |
| `check/signed_sums.py` | `3824` | `f929940b1a7b798f361b0b545caa074fa3c6c81c8ef23b885bf460d8a1b564a4` |
| `signed-sums.typ` | `9834` | `44470ddad8d8cdb44209b3d40d6693a4f84c6f3e7c5fda07d57bdd426d14a7ed` |
| `verify_packet.py` | `958` | `fb204720da7ff81a5ed52cd62fdd102fdd1daedb009bad3e1d000f7eb7a38ad7` |

## 4. Release & Publication Boundary

Everything in this folder is meant for publication.
