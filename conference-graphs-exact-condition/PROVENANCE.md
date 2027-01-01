# PROVENANCE: Conference graphs and sums of two squares: the classical condition is exact

- **Work ID:** `conference-graphs-exact-condition`
- **Discovered / Produced By:** BIOS × Delirium Research Lab, AI-assisted (Claude Opus 5.6)
- **Discovery Date (UTC):** `2027-01-01T20:39:00Z`
- **Verified Date (UTC):** `2027-01-01T20:45:16Z`
- **Verification Class:** `written_proof_model_reviewed`
- **Public Status:** `published: 2027-01-01`

The packet shows that for conference parameters with v >= 13 not a square a positive definite unimodular lattice with the identity and both parity conditions of the adjacency matrix exists if and only if v is a sum of two squares. The existence of the open graphs is not decided.

## 1. System Attribution (What Found What)

| Component | Contribution | Date (UTC) | Artifact |
|---|---|---|---|
| Claude Opus 5.6 | the choice of the determinant over the quadratic field, the local lattices, the product formula, the text and the program | 2027-01-01 | this folder |
| V. Belevitch; J. H. van Lint, J. J. Seidel | the necessity of the condition | 1950, 1966 | cited in the note |
| A. E. Brouwer | the table of parameters | read on 2027-01-01 | numbers quoted in the note |

## 2. Verification Checks Passed

| Check | Tool | Verdict |
|---|---|---|
| Determinant and product formula for all 176 non-square sums of two squares v = 1 (mod 4), 13 <= v <= 1300 | `check/conference.py` | as stated |
| Local lattices as explicit matrices for a sample of v, also with square factors | `check/conference.py` | the identity, the parities and unimodularity hold |
| The form over the quadratic field for the Paley graphs on 13, 17, 29, 37 and 41 vertices | `check/conference.py` | determinant, types at 2 and Hasse symbols as predicted |
| The hashes and the program in one run | `python3 verify_packet.py` | PACKET VERIFIED |
| Model review | GPT-6.3 Astra, blind, with its own program; the changed lines read by a separate Claude reader | proof confirmed, no gap found; wording corrected as requested |

## 3. Primary Artifacts

| Path | Bytes | SHA-256 |
|---|---:|---|
| `CITATION.cff` | `1341` | `74cb5dad1816b04a841daeb8441d5b7222c973ff7aa1fa3ab9dc3a46a8b53523` |
| `Conference-Exact.pdf` | `172950` | `8cf2a119a012ded457d65ccbcc0c2620626e9da0012aac6f84b4a5735b483b61` |
| `LICENSE-CODE` | `1086` | `b21bfeda8dbf771eb46b3fd19cd8eb3ae2106e5a0fc4f283e3705a0ddf06cc5d` |
| `LICENSE-TEXT` | `533` | `d06ccc1ab58bf98fc7db8a4503b0f15eb8b631e29416facb5190fee8384411fb` |
| `README.md` | `2178` | `4a8ffe6b4599f9206a1a6d95e1ecd2c53b4dadfa4a9c9872d2a028e413e977f5` |
| `RU.md` | `3017` | `c88a2869dc97341c7da4e3eee450b1500e068043c1387738c9b9a54c77f2ec4d` |
| `check/conference.py` | `13203` | `7eb4088f4764e9b60855c1efed12ad84b269fee6c56eb36cad13033badee212a` |
| `conference-exact.typ` | `13267` | `3202c762c5cd37e1df8001a790f7bfdcfa3a74f7f8c100d600ca8c8ce2d91ed0` |
| `refs.yml` | `1050` | `5a481fa5ddd18dda96097fcd47abe938e7e11a4a75f0ac5a6d4ad5368209bc7e` |
| `verify_packet.py` | `953` | `2c294f89ea7bb8e696fb5935b49dafd9538b540616c40e08861bb806942c6d99` |

## 4. Release & Publication Boundary

Everything in this folder is meant for publication.
