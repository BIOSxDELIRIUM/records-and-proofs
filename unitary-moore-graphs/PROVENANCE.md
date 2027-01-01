# PROVENANCE: Unitary Moore graphs

- **Work ID:** `unitary-moore-graphs`
- **Discovered / Produced By:** BIOS × Delirium Research Lab, AI-assisted (Claude Opus 5.6)
- **Discovery Date (UTC):** `2027-01-01T18:40:00Z`
- **Verified Date (UTC):** `2027-01-01T19:07:02Z`
- **Verification Class:** `written_proof_model_reviewed`
- **Public Status:** `published: 2027-01-01`

The packet studies the matrix equation of Moore graphs of diameter 2 for unitary matrices of any size. Solutions exist exactly for the degrees q^2+q+1, q >= 1. The Petersen graph and the Hoffman-Singleton graph are the first two members of a family with full symmetry. A tripling step leads from degree 7 to degree 57 (size 92820) and from degree 3 to degree 21 (size 3, the smallest possible). The existence of the graph of degree 57 stays open.

## 1. System Attribution (What Found What)

| Component | Contribution | Date (UTC) | Artifact |
|---|---|---|---|
| Claude Opus 5.6 | numerical search by alternating projections that first found the solution of degree 21, its explanation by the Fano plane, the tripling theorem, the identification of the two known graphs, the text and the program | 2027-01-01 | this folder |
| M. Fickus, J. W. Iverson, J. Jasper, D. G. Mixon | the family of totally symmetric solutions for rectangular Young diagrams (arXiv:2406.19542, Theorem 5.3) | 2024 | cited in the note |

## 2. Verification Checks Passed

| Check | Tool | Verdict |
|---|---|---|
| The formula for degree 21 and size 3, equation (1) and unitarity of all blocks in the ring of Eisenstein integers | `check/unitary.py` | as stated |
| The tripling with all 35 triples of 7 points (degree 21, size 15) in exact arithmetic | `check/unitary.py` | as stated |
| Lemma 1 for q = 1, 2, 3 (dimensions 1, 5, 462) in exact fractions | `check/unitary.py` | as stated |
| The Petersen graph from S_2 and the Hoffman-Singleton graph from the outer automorphism of S_6, A^2 + A = (k-1)I + J | `check/unitary.py` | as stated |
| The hashes and `check/unitary.py` in one run | `python3 verify_packet.py` | PACKET VERIFIED |
| Model review | GPT-6.3 Astra, blind, with its own program; the changed lines read by a separate Claude reader | the proofs confirmed, one more case of the tripling (degree 21, size 12) tested; three changes of wording requested and made |

## 3. Primary Artifacts

| Path | Bytes | SHA-256 |
|---|---:|---|
| `CITATION.cff` | `1507` | `415d761de93270c7d1e0942b489116b575d7ebbfd403ce701c0b0faf978d7c44` |
| `LICENSE-CODE` | `1086` | `b21bfeda8dbf771eb46b3fd19cd8eb3ae2106e5a0fc4f283e3705a0ddf06cc5d` |
| `LICENSE-TEXT` | `530` | `b1b49206f132a3509be7c863416dc651ddce3b7aadea3ae03816291a4a65d69d` |
| `README.md` | `2969` | `51a5ee588bea2e02f7dd536d9d21b569849f3d158c7ed8700e252f783286fc83` |
| `RU.md` | `4309` | `6245f1c8c705857215e0b4d9cb038a202093f8eb01176711979f03c2f3de65d6` |
| `Unitary-Moore-Graphs.pdf` | `215371` | `05e904ec6453a7557590cd297db4a38c995f672dcb0c25a217364d192a436945` |
| `check/unitary.py` | `7998` | `ec3931c1e9610b1c81db15074576dd5f4abc807714fe59e84a4ce20e20f282b4` |
| `refs.yml` | `2036` | `85d69aa750cc78ade3532c6d949db7723ad091a7ca8d5baa5984134338b936c7` |
| `unitary-moore-graphs.typ` | `16660` | `d2023c6575fc7ca8616df046ead3a69f8bf1c20897bab5ba2f18494aa614b0f0` |
| `verify_packet.py` | `918` | `973b428c4bcc184287f60a55912187d27c888fd617195b8186ab5126a4ea389c` |

## 4. Release & Publication Boundary

Everything in this folder is meant for publication.
