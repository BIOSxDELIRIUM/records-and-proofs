# PROVENANCE: The runner-up to the star

- **Work ID:** `distance-unbalancedness-trees`
- **Discovered / Produced By:** BIOS × Delirium Research Lab, AI-assisted (GPT-6.3 Astra and Claude Opus 5.6)
- **Discovery Date (UTC):** `2027-01-01T08:03:00Z`
- **Verified Date (UTC):** `2027-01-01T09:47:42Z`
- **Verification Class:** `written_proof_model_reviewed`
- **Public Status:** `published: 2027-01-01`

The packet proves Conjecture 4.3 of S. Miklavic and P. Sparl, Distance-unbalancedness of graphs (arXiv:2011.01635): for n >= 5 exactly one tree has the second smallest distance-unbalancedness. No claim of priority is made.

## 1. System Attribution (What Found What)

| Component | Contribution | Date (UTC) | Artifact |
|---|---|---|---|
| GPT-6.3 Astra | choice of the problem, Theorem 1 and its proof | 2027-01-01 | `runner-up.typ` |
| Claude Opus 5.6 | comparison with the text of the source, line-by-line check of the proof, this presentation, program in `check` | 2027-01-01 | this folder |

## 2. Verification Checks Passed

| Check | Tool | Verdict |
|---|---|---|
| Theorem 1 for all trees with 5 to 16 vertices, from the definition | `check/trees.py` | 32503 trees, no exception |
| Identity (1) and Lemma 2 for the same trees | `check/trees.py` | all hold |
| Table of Miklavic and Sparl, 5 to 15 vertices | `check/trees.py` | all values agree |
| Everything in one run | `python3 verify_packet.py` | PACKET VERIFIED |
| Blind review of the whole packet | GPT-6.3 Astra, separate session | all steps confirmed independently, no error in the mathematics; all remarks are included in this version |

## 3. Primary Artifacts

| Path | Bytes | SHA-256 |
|---|---:|---|
| `CITATION.cff` | `1051` | `b25932e6c1ea48cb67395058e5efac91e01bb7e5e6d90f5fb1be43bec62d0b0c` |
| `LICENSE-CODE` | `1086` | `b21bfeda8dbf771eb46b3fd19cd8eb3ae2106e5a0fc4f283e3705a0ddf06cc5d` |
| `LICENSE-TEXT` | `524` | `2f79db0cafd36107bdec7b38f83a1e89d665ec605206c678f3521294d9b6723a` |
| `README.md` | `1755` | `9befdbb66629e5762828cab59c0abadb43a5d8d44d66601d63df62112025b9c3` |
| `RU.md` | `2940` | `e00b4ffbf54ccb2629fd2fafd2670670a08d8f70c1d150c150d9d5b507cb9cc0` |
| `The-Runner-Up-to-the-Star.pdf` | `142887` | `8fccdb341d7466a752c684dd9a96ec3439d3dfa57335713143328e64e9e482d2` |
| `check/trees.py` | `4386` | `cb0c2897600d420de7635b424e947e2a0e1257c606f5753f80e46e7f14db416d` |
| `runner-up.typ` | `11103` | `996695249400a20869f68bbd9a361a16ba327875588450a999e8e72b17860cdb` |
| `verify_packet.py` | `938` | `a72faa9fff94c166cde474b7271b98d0c86cba2aea4eb092bb5020c41e0b8be2` |

## 4. Release & Publication Boundary

Everything in this folder is meant for publication.
