# PROVENANCE: Open strongly regular graphs that cannot be vertex-transitive

- **Work ID:** `srg-not-vertex-transitive`
- **Discovered / Produced By:** BIOS × Delirium Research Lab, AI-assisted (Claude Opus 5.6)
- **Discovery Date (UTC):** `2027-01-01T20:05:00Z`
- **Verified Date (UTC):** `2027-01-01T20:24:38Z`
- **Verification Class:** `written_proof_model_reviewed`
- **Public Status:** `published: 2027-01-01`

The packet writes the criterion of Djematene and Kovaľ for automorphisms of odd prime order of strongly regular graphs in a closed form and applies it to Brouwer's table: 66 open parameter sets have no Cayley graph, 32 of them have no vertex-transitive graph. The existence of the graphs is not decided.

## 1. System Attribution (What Found What)

| Component | Contribution | Date (UTC) | Artifact |
|---|---|---|---|
| Claude Opus 5.6 | the closed form and its proof by the product formula, the corollaries, the list, the text and the program | 2027-01-01 | this folder |
| D. Djematene, A. Kovaľ | the comparison of determinants modulo 1 - zeta_p and the first exclusions (eleven parameter sets) | 2026 | cited in the note |
| A. E. Brouwer | the table of parameters | read on 2027-01-01 | `data/open_sets.txt` (numbers only) |

## 2. Verification Checks Passed

| Check | Tool | Verdict |
|---|---|---|
| Both sides of the product formula for 71 triples (graph, automorphism, eigenvalue), fixed vertices allowed, in exact integers | `check/reciprocity.py` | agree |
| The condition for triangular graphs T(n) and cyclic Steiner triple systems, n < 30000 prime | `check/reciprocity.py` | 395 and 250 cases, no violation |
| The list of 66 pairs with its marks T and A | `check/reciprocity.py` | recomputed |
| The hashes and the program in one run | `python3 verify_packet.py` | PACKET VERIFIED |
| Model review | GPT-6.3 Astra, blind, with its own program; the changed lines read in a second run | proofs confirmed, no gap found; wording corrected as requested |

## 3. Primary Artifacts

| Path | Bytes | SHA-256 |
|---|---:|---|
| `CITATION.cff` | `1356` | `1fca0b4cf2f11d2474391f7c1b2686e7079e983eb56a2d993465ffffe69fcc62` |
| `LICENSE-CODE` | `1086` | `b21bfeda8dbf771eb46b3fd19cd8eb3ae2106e5a0fc4f283e3705a0ddf06cc5d` |
| `LICENSE-TEXT` | `554` | `5c75003a5c1b87e678cc6b574272d194c3eca7a828ffd2f05f542e9e59b6c8fe` |
| `README.md` | `2353` | `db95e5abd2ecc6b02c648cf4f7fcc144390310e74f5f35ae7d7b8e8c282e7449` |
| `RU.md` | `3162` | `0d68cc4a6b5b5e17cc885b21e4c92c8f3d5be5850d8896620d66b4d1b6bab8f9` |
| `Reciprocity-SRG.pdf` | `256046` | `4702b04748467c6a9f7263b525148febac3fc384f8dccec48950d834a6538537` |
| `check/reciprocity.py` | `16675` | `f2654c7c77f7e01f3b9424e4f771c760bdbb7a75eb644c9de6e5329813bfd26c` |
| `data/excluded.txt` | `1503` | `00e3b296eeffc3777bc332c8638fadf729f5a4bf51073807baeea706febeec4f` |
| `data/open_sets.txt` | `18137` | `729069c609344479134cb2d9be7b5f7c400a373b3515a75ae8a9f182bc69e00b` |
| `reciprocity-srg.typ` | `19662` | `47ac11f1ad8547de75c744e79d8e4e08484b821dfa7d6680d5b9cf25f915ee82` |
| `refs.yml` | `2086` | `71f317b04a6a053b1e656ccc739ae4430f3fced69d37d63bb1900a659f562791` |
| `verify_packet.py` | `950` | `294c22ae676d6332cb5a450726d9d15bb8605bea7c9b97b339840bc5cf6f3858` |

## 4. Release & Publication Boundary

Everything in this folder is meant for publication.
