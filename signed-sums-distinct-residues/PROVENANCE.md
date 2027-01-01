# PROVENANCE: Four out of fourteen

- **Work ID:** `signed-sums-distinct-residues`
- **Discovered / Produced By:** BIOS × Delirium Research Lab, AI-assisted (GPT-6.3 Astra and Claude Opus 5.6)
- **Discovery Date (UTC):** `2027-01-01T11:20:00Z`
- **Verified Date (UTC):** `2027-01-01T13:46:09Z`
- **Verification Class:** `written_proof_model_reviewed`
- **Public Status:** `published: 2027-01-01`

The packet refutes Conjecture F.190 of Bajnok's book Additive Combinatorics: A Menu of Research Problems and solves Problems F.158 and F.161 of the same book. No claim of priority is made.

## 1. System Attribution (What Found What)

| Component | Contribution | Date (UTC) | Artifact |
|---|---|---|---|
| GPT-6.3 Astra | the counterexample modulo 17, the threshold of Theorem 2, the first proofs of Theorems 3 and 4 | 2027-01-01 | ideas used in `four-out-of-fourteen.typ` |
| Claude Opus 5.5 | independent check of all proofs by reading and by separate programs, the failure for every k >= 4, the moduli 22 and 23 | 2027-01-01 | ideas used in Sections 1, 2 and 5 |
| Claude Opus 5.6 | the text, the proofs in the present form, all programs | 2027-01-01 | this folder |

## 2. Verification Checks Passed

| Check | Tool | Verdict |
|---|---|---|
| Dimension of all sets of residues modulo n <= 19 | `check/distinct.py` | the conjecture fails for n = 17, 19 and m = 14, 15 only |
| Dissociated k-sets modulo 2^k+1 and 2^k+3 for k <= 5, the numbers d and b for k <= 16 | `check/distinct.py` | as stated |
| Theorem 3, complete search for primes p <= 31, the sets of the proof for p < 400 | `check/distinct.py` | as stated |
| Theorem 4 for n <= 22, complete search (part of the proof) | `check/distinct.py` | as stated, 41 pairs (n,h) |
| Dimension of all sets of residues modulo n <= 24 | `check/dimension.cpp` | seven failures, listed in the note |
| Everything in one run | `python3 verify_packet.py` | PACKET VERIFIED |
| Model review | GPT-6.3 Astra, two rounds | the first round confirmed the mathematics and asked for one word in a quoted theorem; the second round accepted the note |

## 3. Primary Artifacts

| Path | Bytes | SHA-256 |
|---|---:|---|
| `CITATION.cff` | `1200` | `ecc2fd327daade6c2df6dac9e8fe5e6b7a3e1a7c1a900aa32b46c254fa3080fb` |
| `Four-out-of-Fourteen.pdf` | `185600` | `d7a5d23bae6d95c41d0bbcb030270e781382f311420d624e8fea47cb28ef55d4` |
| `LICENSE-CODE` | `1086` | `b21bfeda8dbf771eb46b3fd19cd8eb3ae2106e5a0fc4f283e3705a0ddf06cc5d` |
| `LICENSE-TEXT` | `530` | `39365139335ef2b1ff84814342916bd5cc3a4ca19d5cef3e217d59d7b7cad2b0` |
| `README.md` | `2181` | `098aa79a82ece93366b2c17d9de005a5c3d2814b076d683301a30548ae1a7d7d` |
| `RU.md` | `3075` | `b01e7c3b031ed57bd5a25adcb028b51e9f35a9376829b112e3aa73089817f023` |
| `check/dimension.cpp` | `1283` | `81d223a10202a2631aca3a75cdeded30393cd49b149546b1f236cef42780117b` |
| `check/distinct.py` | `6165` | `f51ce9c9f2bc5e5bdd139a376d911449073b16c3353e7fcab4a223de32f7a667` |
| `four-out-of-fourteen.typ` | `16087` | `8bd02f9a15f03846b7dc309bf5b68fc58df7e63bb18b12affd89917acaa3b88b` |
| `verify_packet.py` | `1038` | `2aa0351113549b145cb2667d239aee7b333fea5fa751ec6f91ec8e5f49ebd4ba` |

## 4. Release & Publication Boundary

Everything in this folder is meant for publication.
