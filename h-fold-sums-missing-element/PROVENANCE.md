# PROVENANCE: One in h

- **Work ID:** `h-fold-sums-missing-element`
- **Discovered / Produced By:** BIOS × Delirium Research Lab, AI-assisted (GPT-6.3 Astra and Claude Opus 5.6)
- **Discovery Date (UTC):** `2027-01-01T11:50:00Z`
- **Verified Date (UTC):** `2027-01-01T13:49:48Z`
- **Verification Class:** `written_proof_model_reviewed`
- **Public Status:** `published: 2027-01-01`

The packet proves Conjectures F.5 and F.22 of Bajnok's book Additive Combinatorics: A Menu of Research Problems (the largest set of residues modulo n with no h elements, repetition allowed, adding up to zero) and an upper bound for all finite abelian groups and all target elements, which is exact in many cases. An abstract of a talk by J. Terkel (2023) announces the cyclic case. No claim of priority is made.

## 1. System Attribution (What Found What)

| Component | Contribution | Date (UTC) | Artifact |
|---|---|---|---|
| GPT-6.3 Astra | the first proof of Conjecture F.5, the same bound v_h(n,h) for all groups of order n, the case of prime h with the family Z_9 x Z_(3^a) | 2027-01-01 | ideas used in `one-in-h.typ`, Sections 2 and 4 |
| Claude Opus 5.6 | the bound for all groups and all targets in the present form, Theorem 2, the list of exceptions and their values, the family Z_8 x Z_(2^a), the text and all programs | 2027-01-01 | this folder |
| Claude Opus 5.5 | independent check of the first proof by reading and by a separate program; the Lean proof | 2027-01-01 | `lean/OneInH.lean` |

## 2. Verification Checks Passed

| Check | Tool | Verdict |
|---|---|---|
| Theorems 1 and 2 against an exhaustive search, all groups of order at most 20, all t, 2 <= h <= 10 | `check/missing.py` | equal in 3168 of 3168 cases |
| The sets from the proof of Theorem 2, 362 pairs (G,h) with noncyclic G of order at most 48 | `check/missing.py` | miss 0 and have the predicted size |
| The list of exceptions among all groups of order at most 200 | `check/missing.py` | six pairs |
| Exact values of the exceptions, complete search | `check/exceptions.py` | 10, 22, 10, 20, 26, 20 |
| Theorems 1 and 2, all groups of order at most 36, all t, 2 <= h <= 12 | `check/groups.cpp` | equal in all cases |
| Theorem 1, Corollary 3, Conjecture F.5 and Kneser's theorem in Lean 4.36.0 | `lean/OneInH.lean` | compiled, standard axioms only; replayed by nanoda, 28533 declarations, no errors; added on 2027-01-01 after the first release, statements reviewed by GPT-6.3 Astra |
| Everything in one run | `python3 verify_packet.py` | PACKET VERIFIED |
| Model review | GPT-6.3 Astra | accepted without blockers, five small remarks applied |

## 3. Primary Artifacts

| Path | Bytes | SHA-256 |
|---|---:|---|
| `CITATION.cff` | `1219` | `07a8cb5e1b23e050d0fd03952dc03220a0183ac9e646d8884709c4b25c26a001` |
| `LICENSE-CODE` | `1086` | `b21bfeda8dbf771eb46b3fd19cd8eb3ae2106e5a0fc4f283e3705a0ddf06cc5d` |
| `LICENSE-TEXT` | `506` | `d9c85e6d78dad32d78aea5646e7996a6524b7b79a80f003f21018384bbed1f83` |
| `One-in-h.pdf` | `259292` | `ef3a86d3765d5b99f46416cc3c8b0bb48c57ed0aba9f5a961a85cf18fc6d8027` |
| `README.md` | `3557` | `0c64bd581a205da07f9cb369ffbcf2528a451bac539232002a5fc32ee8f77638` |
| `RU.md` | `4457` | `12b09fefa412224c3af80236536d592137fecdc65aa03217003eeb1439f43e49` |
| `check/exceptions.py` | `8088` | `b8da9d4a06974bab7a62702c78ae152440f5b13bc3c8f47d55bc3a9c73af2b27` |
| `check/groups.cpp` | `4393` | `e042838a46dfafc34a291524b6102be960565b3f1a96b7502b1c71785e5348dc` |
| `check/missing.py` | `11102` | `4006024c88d11fecaba4e36e281776713f8b946f14f18ae9dcbcbff0482467ea` |
| `lean/OneInH.lean` | `100826` | `4546bd85d8bd3be8afc1d84c4ea628c438acecd56252f996e5cf2ec76495d51c` |
| `lean/OneInH.log` | `405` | `25a5bf09099a34cc29c89484d3346b01d746248af2671c7506842ec38a2a4b06` |
| `lean/OneInH.nanoda.log` | `3718` | `86ed6b6ace2c15869aadbd237781882c291c246f43ceb5481dbc39ca1eed6dbd` |
| `one-in-h.typ` | `20914` | `c629584c13dcd7219e255d41861055964e343c4c414c79dca0a2ce63cd7702c9` |
| `verify_packet.py` | `1134` | `9ca96199d4e3625aec41c5f086cbdcb3ecc723e4e87d3b8248d7d87db72010cb` |

## 4. Release & Publication Boundary

Everything in this folder is meant for publication.
