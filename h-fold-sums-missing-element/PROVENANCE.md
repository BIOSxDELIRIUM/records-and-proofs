# PROVENANCE: One in h

- **Work ID:** `h-fold-sums-missing-element`
- **Discovered / Produced By:** BIOS × Delirium Research Lab, AI-assisted (GPT-6.3 Astra and Claude Opus 5.6)
- **Discovery Date (UTC):** `2027-01-01T11:50:00Z`
- **Verified Date (UTC):** `2027-01-01T13:34:19Z`
- **Verification Class:** `written_proof_model_reviewed`
- **Public Status:** `published: 2027-01-01`

The packet proves Conjectures F.5 and F.22 of Bajnok's book Additive Combinatorics: A Menu of Research Problems (the largest set of residues modulo n with no h elements, repetition allowed, adding up to zero) and an upper bound for all finite abelian groups and all target elements, which is exact in many cases. An abstract of a talk by J. Terkel (2023) announces the cyclic case. No claim of priority is made.

## 1. System Attribution (What Found What)

| Component | Contribution | Date (UTC) | Artifact |
|---|---|---|---|
| GPT-6.3 Astra | the first proof of Conjecture F.5, the same bound v_h(n,h) for all groups of order n, the case of prime h with the family Z_9 x Z_(3^a) | 2027-01-01 | ideas used in `one-in-h.typ`, Sections 2 and 4 |
| Claude Opus 5.6 | the bound for all groups and all targets in the present form, Theorem 2, the list of exceptions and their values, the family Z_8 x Z_(2^a), the text and all programs | 2027-01-01 | this folder |
| Claude Opus 5.5 | independent check of the first proof by reading and by a separate program | 2027-01-01 | no file in this folder |

## 2. Verification Checks Passed

| Check | Tool | Verdict |
|---|---|---|
| Theorems 1 and 2 against an exhaustive search, all groups of order at most 20, all t, 2 <= h <= 10 | `check/missing.py` | equal in 3168 of 3168 cases |
| The sets from the proof of Theorem 2, 362 pairs (G,h) with noncyclic G of order at most 48 | `check/missing.py` | miss 0 and have the predicted size |
| The list of exceptions among all groups of order at most 200 | `check/missing.py` | six pairs |
| Exact values of the exceptions, complete search | `check/exceptions.py` | 10, 22, 10, 20, 26, 20 |
| Theorems 1 and 2, all groups of order at most 36, all t, 2 <= h <= 12 | `check/groups.cpp` | equal in all cases |
| Everything in one run | `python3 verify_packet.py` | PACKET VERIFIED |
| Model review | GPT-6.3 Astra | accepted without blockers, five small remarks applied |

## 3. Primary Artifacts

| Path | Bytes | SHA-256 |
|---|---:|---|
| `CITATION.cff` | `1219` | `76c1de6421d02b507f95425626c04e34522e3f6def7a7b8ad6ecec5cb2820554` |
| `LICENSE-CODE` | `1086` | `b21bfeda8dbf771eb46b3fd19cd8eb3ae2106e5a0fc4f283e3705a0ddf06cc5d` |
| `LICENSE-TEXT` | `506` | `d9c85e6d78dad32d78aea5646e7996a6524b7b79a80f003f21018384bbed1f83` |
| `One-in-h.pdf` | `255917` | `784d5b1d09cc41fd6600b3b9a420d2645ad71a916f202735daba790a0ee905e4` |
| `README.md` | `2744` | `8fdc3e7e5fd18213e129cd685e817b2d09470dbc5fa652a7e1fe8d8d56fdf0a4` |
| `RU.md` | `3818` | `8b9637cee83866ff7b354a447fa04ddb0334c2edd273bebe635b586ca30a95e0` |
| `check/exceptions.py` | `8088` | `b8da9d4a06974bab7a62702c78ae152440f5b13bc3c8f47d55bc3a9c73af2b27` |
| `check/groups.cpp` | `4393` | `e042838a46dfafc34a291524b6102be960565b3f1a96b7502b1c71785e5348dc` |
| `check/missing.py` | `11102` | `4006024c88d11fecaba4e36e281776713f8b946f14f18ae9dcbcbff0482467ea` |
| `one-in-h.typ` | `20134` | `2f83dc3092a27f29d07888472b0a18e13d5e7af5f0de55341b568076b1528389` |
| `verify_packet.py` | `1134` | `9ca96199d4e3625aec41c5f086cbdcb3ecc723e4e87d3b8248d7d87db72010cb` |

## 4. Release & Publication Boundary

Everything in this folder is meant for publication.
