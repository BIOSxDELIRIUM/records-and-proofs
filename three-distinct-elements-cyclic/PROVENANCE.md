# PROVENANCE: Thirty-nine instead of forty

- **Work ID:** `three-distinct-elements-cyclic`
- **Discovered / Produced By:** BIOS × Delirium Research Lab, AI-assisted (GPT-6.3 Astra and Claude Opus 5.6)
- **Discovery Date (UTC):** `2027-01-01T11:09:00Z`
- **Verified Date (UTC):** `2027-01-01T11:17:59Z`
- **Verification Class:** `written_proof_model_reviewed`
- **Public Status:** `published: 2027-01-01`

The packet refutes Conjecture D.56 in Bajnok's book "Additive Combinatorics: A Menu of Research Problems" on the smallest number of sums of three distinct elements of a subset of a cyclic group, and determines the exact minimum and all extremal sets for two infinite families. The analogous counterexample for two summands by A. Romman (November 2026) is credited. No claim of priority is made.

## 1. System Attribution (What Found What)

| Component | Contribution | Date (UTC) | Artifact |
|---|---|---|---|
| GPT-6.3 Astra | the counterexample, the two families, the lower bound by levels (one session on the whole book) | 2027-01-01 | `thirty-nine.typ` |
| Claude Opus 5.6 | line-by-line check, an independent program for the lower bound, the smallest modulus, this presentation, the program in `check` | 2027-01-01 | this folder |

## 2. Verification Checks Passed

| Check | Tool | Verdict |
|---|---|---|
| 39 sums modulo 410, conjectured minimum 40 | `check/triples.py` | confirmed |
| Lower bound for all 212 and 1210 partitions, extremal sets | `check/triples.py` | 39 and 59, one affine class each |
| Everything in one run | `python3 verify_packet.py` | PACKET VERIFIED |
| Blind review | GPT-6.3 Astra | accepted, no blockers; five small remarks applied |

## 3. Primary Artifacts

| Path | Bytes | SHA-256 |
|---|---:|---|
| `CITATION.cff` | `938` | `513ac3dfe2ebdb91967b50de04446eeb2d4b921cbbb06c888fe9696603d99692` |
| `LICENSE-CODE` | `1086` | `b21bfeda8dbf771eb46b3fd19cd8eb3ae2106e5a0fc4f283e3705a0ddf06cc5d` |
| `LICENSE-TEXT` | `529` | `b8ae8f3df388d05956ccb673526f3773a31d77684471c64664f38ba5dea05e2f` |
| `README.md` | `2004` | `64f7ef3f6c7fe4ef8bbb048c6b2349716e2db71b086482b72f25e4817da5bf61` |
| `RU.md` | `2926` | `5466cfad29cb6a1e86ae88fa8b05f5b892c77066b90f28b99887fbb917bec431` |
| `Thirty-Nine-Instead-of-Forty.pdf` | `158969` | `b27dc7ffccd8fe8e0d9b2f8b59417f4d696d2114f694385d8c08607518c51bf3` |
| `check/triples.py` | `4290` | `2be1b537fcd76cda604ed0f2f213bfb7bfd16e3772f8c37719ada0568d15c0ad` |
| `thirty-nine.typ` | `12443` | `4ddbbf9f63ebcc73125c779f8eba840397a739e53e776c637a250d33c1cc49cb` |
| `verify_packet.py` | `1028` | `9bdb0279f6931f4623ccfa87b118fb45423dda79589b913acff665dfbab9c8b8` |

## 4. Release & Publication Boundary

Everything in this folder is meant for publication.
