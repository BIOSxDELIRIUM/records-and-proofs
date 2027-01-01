# PROVENANCE: More properties never give more SETs

- **Work ID:** `kaplan-set-conjecture`
- **Discovered / Produced By:** BIOS × Delirium Research Lab, AI-assisted (GPT-6.3 Astra and Claude Opus 5.6)
- **Discovery Date (UTC):** `2027-01-01T06:34:00Z`
- **Verified Date (UTC):** `2027-01-01T07:09:04Z`
- **Verification Class:** `formal_plus_computation`
- **Public Status:** `published: 2027-01-01`

The packet proves Conjecture 2012.1 of N. Kaplan for all sizes n >= 1 and lists the largest numbers of SETs for the deck of 81 cards. No claim of priority is made.

## 1. System Attribution (What Found What)

| Component | Contribution | Date (UTC) | Artifact |
|---|---|---|---|
| GPT-6.3 Astra | proof of Theorem 1, first version of the table for 81 cards | 2027-01-01 | `kaplan-lines.typ` |
| Claude Opus 5.6 | choice of the problem, line-by-line check and new presentation of the proof, programs in `check`, explicit sets | 2027-01-01 | this folder |
| GPT-6.3 Astra, separate blind run | second computation of the table for 28 to 81 cards, without access to the first | 2027-01-01 | not included, same values |
| GPT-6.3 Astra | Lean 4 formalisation of Theorem 1 | 2027-01-01 | `lean/SetMaximum.lean` |

## 2. Verification Checks Passed

| Check | Tool | Verdict |
|---|---|---|
| Theorem 1 (`kaplan_span`, `maximum_eq`) | Lean 4.36.0, Mathlib `fc4f59e577fe` | compiled, axioms `propext`, `Classical.choice`, `Quot.sound` |
| The same proofs | leanchecker 4.36.0; nanoda 0.4.17 (independent kernel) | no errors, 19981 declarations |
| Maxima in dimension 3 | `check/all_subsets.cpp` | all 2^27 subsets |
| Inequalities of Lemmas 3, 5 and 6 with exact values for h = 3, 9, 27 | `check/lemmas.py` | all hold |
| Explicit sets for 0 to 81 cards, upper bounds for 28 to 47 and 61 to 81 | `check/deck.py` | table confirmed |
| Upper bounds for 48 to 60 cards | `check/deck.cpp` | 444582962 pairs of levels, no exception |
| Everything in one run | `python3 verify_packet.py` | PACKET VERIFIED |
| Blind review of the proof | GPT-6.3 Astra, separate session | accepted in the second round, no blocking points |

## 3. Primary Artifacts

| Path | Bytes | SHA-256 |
|---|---:|---|
| `CITATION.cff` | `1173` | `581f83fa78250dc4dc28f35ccc54921a0904311974855f4c49bedd3abdeb3660` |
| `LICENSE-CODE` | `1086` | `b21bfeda8dbf771eb46b3fd19cd8eb3ae2106e5a0fc4f283e3705a0ddf06cc5d` |
| `LICENSE-TEXT` | `593` | `f3938b911a86ce0af13845e328089774a6171a66f402871d0fbde1846a3661f5` |
| `More-Properties-Never-Give-More-SETs.pdf` | `276689` | `f27c88a4299fa95c39f48d928955222aa3d0d536cfeb2da164ee35f0de590179` |
| `README.md` | `3446` | `5d489ac33a89307e7742c312907de0a50b7efa9a00a9aac117b9d68fa4049001` |
| `RU.md` | `3552` | `5b663d5cafb5eadb10c2acd2c08a98cded93d3d68b9bb130281f97941b638186` |
| `check/all_subsets.cpp` | `1444` | `76f67ea74216ff3a104c43473e8590a586b800254a8b0aa4313e5087324add1d` |
| `check/deck.cpp` | `6852` | `94e8d628ed51e301a2f66b655ada7398ecece70168e41d5b677381469cf8a1b7` |
| `check/deck.py` | `1935` | `d4020c161b7d82cae9846262641a155366bd9fa47320a36969a932776ce9ae06` |
| `check/lemmas.py` | `3075` | `ad624163e49d81b231bc26e7d3b01860d1e96d9891f7988363bb1bb2a47437da` |
| `data/maxima.txt` | `17138` | `1a64db1f49e47ef4e793267362178c44263a1ccd37c522b8a6dfd77f3d1a8b85` |
| `kaplan-lines.typ` | `21120` | `9f2a4adc13ddf3beb0c6df5f74ee1aabcf676dfaf0bcc6164b2ac9fda741b4f5` |
| `lean/SetMaximum.lean` | `55530` | `8394e4022d6554e41e335d4d9f23d1a43a9d4a9eb27df6eb17ebdc0aa204f219` |
| `lean/SetMaximum.log` | `255` | `71c32d256af387a999a692416ea4ab7ef75da1ef55bbab2adc29837da51d15c2` |
| `lean/SetMaximum.nanoda.log` | `1213` | `8ae7e9f51c8e40bcd0b0993862bcb8853c3e6fe10cb2abcfa6c50fa0ca3c93b5` |
| `verify_packet.py` | `2348` | `ae5731bb1696b525c16f758cd2ff62413afe1eb6e02096af6d83ef6c5097b613` |

## 4. Release & Publication Boundary

Everything in this folder is meant for publication.
