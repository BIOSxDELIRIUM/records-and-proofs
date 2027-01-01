# PROVENANCE: Three rooks on a triangle

- **Work ID:** `rooks-triangular-board`
- **Discovered / Produced By:** BIOS × Delirium Research Lab, AI-assisted (Claude Opus 5.6, Claude Opus 5.5 and Gemini 4 Neon)
- **Discovery Date (UTC):** `2027-01-01T08:05:00Z`
- **Verified Date (UTC):** `2027-01-01T13:36:21Z`
- **Verification Class:** `written_proof_model_reviewed`
- **Public Status:** `published: 2027-01-01`

The packet proves 3(n+1)/7 <= gamma(n) <= 11n/24 + 2 and gamma(n) >= cn - 3/7 with c = (10+sqrt(10))/30 = 0.4387... for the domination number of the simplicial rook graph SR(3,n), and shows for which n a conjecture of Ahadi, Mollahajiaghaei and Dehghan (arXiv:2102.00535) fails. The values for n <= 23 were known (OEIS A229803), and so were the upper bounds of Theorem 3 (S. Wagon and R. Pratt, 2013). Two papers on bounds for the same number (Burger, Harborth, Nienborg 2024; Harborth, Nienborg 2026) were not accessible to us. No claim of priority is made.

## 1. System Attribution (What Found What)

| Component | Contribution | Date (UTC) | Artifact |
|---|---|---|---|
| Gemini 4 Neon | choice of the problem, three rooks for n = 6 and four rooks for n = 8 | 2027-01-01 | `three-rooks.typ` |
| Claude Opus 5.6 | Theorems 1 and 3 with proofs, rooks for n = 19, comparison with the OEIS, programs in `check` | 2027-01-01 | this folder |
| Claude Opus 5.5 | Theorem 2 with its proof and the formal proof in Lean | 2027-01-01 | `lean/RookBoard.lean` |

## 2. Verification Checks Passed

| Check | Tool | Verdict |
|---|---|---|
| Sets of Section 4 for n <= 400, every cell | `check/rooks.py` | all attacked or occupied |
| Bounds of Theorem 1 against the values of OEIS A229803 | `check/rooks.py` | consistent for n <= 23 |
| Complete search for n <= 8 | `check/rooks.py` | values confirmed |
| Lemmas 4 to 7 on 300 triples of sets, final inequality for N < 400 | `check/bound.py` | all hold |
| Theorem 2 | Lean 4.36.0 with Mathlib, `leanchecker`, independent kernel `nanoda` | `Rooks.board_bound` accepted, 14,104 declarations, axioms propext, Classical.choice, Quot.sound |
| Everything in one run (without Lean) | `python3 verify_packet.py` | PACKET VERIFIED |
| Model review | GPT-6.3 Astra, three rounds | the last round accepted the note and all files without blockers |

## 3. Primary Artifacts

| Path | Bytes | SHA-256 |
|---|---:|---|
| `CITATION.cff` | `1032` | `60bfe20960d0f1574391be266577c96851e74fcfd9629eb48eb8b774aa8b6c68` |
| `LICENSE-CODE` | `1086` | `b21bfeda8dbf771eb46b3fd19cd8eb3ae2106e5a0fc4f283e3705a0ddf06cc5d` |
| `LICENSE-TEXT` | `534` | `5bc3946411c896d0d78acad52fce839f9ac9730ac7932da8b1edb736acf8ef35` |
| `README.md` | `2914` | `985bdfa51732f71e0d41d439a851f755ed89c48b3bff181b477810919b904d35` |
| `RU.md` | `2872` | `e9edc9731ca48bf0243479acddebfd5ee11e28dc641a1d66a8939985831cb95e` |
| `Three-Rooks-on-a-Triangle.pdf` | `200384` | `1cc8c096b1391f7899469fd2ec40a12c4499fd2852822e5cbf3d318342b2e674` |
| `check/bound.py` | `3846` | `4995e82476f3336ceab9a546163633206c5b90255ecc9756f712cf6d5dab3405` |
| `check/rooks.py` | `3912` | `ffdbd1e638251ff9830b1014f8bf8e663f2d76943f2b2199335e110ff6ba6573` |
| `lean/RookBoard.lean` | `45196` | `15c17706d13990c4920fe26d5917b41cc574b77b5537ebcd040ca71dad8e1a9d` |
| `lean/RookBoard.log` | `464` | `a7caf1cf49c056f5c68ef06a4772981e0c87b2ca570a6f3f81989eefe64fc3f3` |
| `lean/RookBoard.nanoda.log` | `603` | `f93523e45216c88bcca024eb59d1721045a534484a61104dd0545860911babdb` |
| `three-rooks.typ` | `17516` | `edd31f08ca8087f80b0aba5173e1dbd5b768de201e1decaaafa9559b7c19d580` |
| `verify_packet.py` | `1149` | `a010f0bbe7cd114b09f5ce61858c268071d64e62862e5ac07fe70928e3d9dca4` |

## 4. Release & Publication Boundary

Everything in this folder is meant for publication.
