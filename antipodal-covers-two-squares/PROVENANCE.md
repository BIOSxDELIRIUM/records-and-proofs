# PROVENANCE: Antipodal covers of complete graphs and sums of two squares

- **Work ID:** `antipodal-covers-two-squares`
- **Discovered / Produced By:** BIOS × Delirium Research Lab, AI-assisted (Claude Opus 5.6)
- **Discovery Date (UTC):** `2027-01-02T01:45:00Z`
- **Verified Date (UTC):** `2027-01-02T03:18:07Z`
- **Verification Class:** `written_proof_model_reviewed`
- **Public Status:** `published: 2027-01-02`

The packet determines for which admissible parameter sets (n, r, c) of antipodal distance-regular covers of complete graphs with integral eigenvalues a > 0 > b there is a positive definite unimodular lattice with all identities and parities of the association scheme: for all except those for which a - b and gcd(z + 1, r), z = a or b, are sums of two coprime squares and one of four congruences holds. In the exceptional cases there is no cover. In the other cases the existence of the covers is not decided.

## 1. System Attribution (What Found What)

| Component | Contribution | Date (UTC) | Artifact |
|---|---|---|---|
| Claude Opus 5.6 | the closed form for all n, the converse, the text and the program | 2027-01-02 | this folder |
| Claude Opus 5.5 | the local-global reduction for association schemes and a first program with the table for n <= 1300 | 2027-01-01 | used for comparison only |
| D. Plummer, A. Kovaľ | the 2-adic test, the 101 exclusions for n <= 1300 and three infinite families | 2026 | cited in the note |
| M. J. Dakessian | the rank congruence, the (25,3,7)-cover and two infinite families | 2026 | cited in the note |

## 2. Verification Checks Passed

| Check | Tool | Verdict |
|---|---|---|
| The 5938 parameter sets with n <= 1300: search for local lattices that does not use the theorems, every certificate verified from scratch with explicit matrices | `check/two_squares.py` | 5837 lattices built, 101 excluded, no disagreement with Theorems 1 and 2 |
| The same for n <= 4000 | `check/two_squares.py 4000` | 18130 sets, 276 excluded, no disagreement |
| All 792 admissible sets with n <= 208 (the finite part of the proof of Theorem 2) | `check/two_squares.py` | no disagreement |
| Corrupted certificates | `check/two_squares.py` | all rejected |
| 474 members of the four known infinite families | `check/two_squares.py` | all excluded by Theorem 1 |
| The hashes and the program in one run | `python3 verify_packet.py` | PACKET VERIFIED |
| Model review | Gemini 4 Neon, blind, the proof in parts; the rewritten passages read in further runs | proofs confirmed, no gap found; wording corrected as requested |

## 3. Primary Artifacts

| Path | Bytes | SHA-256 |
|---|---:|---|
| `CITATION.cff` | `1338` | `6e08e8ba8e183a86019ff22b3ea95ce282d12a0c671c2a56555534b2e41ffc8e` |
| `LICENSE-CODE` | `1086` | `b21bfeda8dbf771eb46b3fd19cd8eb3ae2106e5a0fc4f283e3705a0ddf06cc5d` |
| `LICENSE-TEXT` | `536` | `bb1dc4ee1a1d2cd7436ed633bcec90453c036a59fe20a8830deeac4b98ebd6dd` |
| `README.md` | `3373` | `c343ffc63600c94e1e53f064b983fc4d52f6ca5cf8793973c29e5621a4504669` |
| `RU.md` | `4027` | `3127d87e4fa77f8be78c8c2933e6117ea2cd2048e0f43fdc92ed9fd14e9aaf7b` |
| `Two-Squares-Covers.pdf` | `328868` | `dc44ac1640e8dfdc271f7e6f667abb50801e6b8fa9238958a4c9b4ec19f91a00` |
| `check/two_squares.py` | `29489` | `194b66d775f5b6ef829fbcaeb8177590d8064dbb208d3671b93af80b95a397a2` |
| `refs.yml` | `1117` | `9835a3426c657a5fd42f6e5835e9ee985abd02f146c298da25ab860ce0301246` |
| `two-squares-covers.typ` | `25684` | `f83fc665197a7483f1cbfc704080f35540bbb40ffa875dadcc0c5df58b259c83` |
| `verify_packet.py` | `936` | `b65b1f9e85eba4f29a12436493105fee966cbf46cf50492a0ffb3bb782611764` |

## 4. Release & Publication Boundary

Everything in this folder is meant for publication.
