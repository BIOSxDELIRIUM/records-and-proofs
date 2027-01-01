# PROVENANCE: Two conjectures on partial Moore graphs of degree 57 are false

- **Work ID:** `moore57-partial-graphs`
- **Discovered / Produced By:** BIOS × Delirium Research Lab, AI-assisted (Claude Opus 5.6; the relevant papers were pointed out in a review by GPT-6.3 Astra)
- **Discovery Date (UTC):** `2027-01-01T03:45:00Z`
- **Verified Date (UTC):** `2027-01-01T05:23:08Z`
- **Verification Class:** `formal_plus_computation`
- **Public Status:** `published: 2027-01-01`

The packet refutes two published conjectures. It does not decide whether a Moore graph of degree 57 exists. No claim of priority is made.

## 1. System Attribution (What Found What)

| Component | Contribution | Date (UTC) | Artifact |
|---|---|---|---|
| Claude Opus 5.6 | Theorems 1, 3, 6, Proposition 2, searches for Table 1 and for the graph with 62873 edges, Lean file, programs, text | 2027-01-01 | this folder |
| Claude Opus 5.6 | potential 23-subgraph with strict eigenvalue bounds | 2026-12-31 | `data/partial23_matchings.txt` |
| GPT-6.3 Astra | review of the companion note, pointed to the papers of Smith and Montemanni; review of this note, pointed to the graph of Abajo et al., to the paper of Nagy and to a missing step in Section 4 | 2027-01-01 | not included |

## 2. Verification Checks Passed

| Check | Tool | Verdict |
|---|---|---|
| Negations of both conjectures, general statements of Theorems 1 and 3, the case q = 31 of Theorem 3 (not the remark on Mersenne primes) | Lean 4.36.0, Mathlib `fc4f59e577fe` | compiled, axioms `propext`, `Classical.choice`, `Quot.sound` |
| The same proofs | leanchecker 4.36.0; nanoda 0.4.17 (independent kernel) | no errors, 10020 declarations |
| 30 branches from the definition | `check/thirty_branches.py` | potential 30-subgraph, eigenvalue -29 |
| 31 branches for degree 56 | `check/thirty_one_branches.py` | potential 31-subgraph |
| Cyclic construction, 22 branches | `check/cyclic22.py` | condition on the shifts and whole graph |
| 23 branches, eigenvalue bounds | `check/eigenvalues23.cpp` | strict, integer arithmetic; no leaf of a 24th branch |
| Construction from the plane of order 49 | `check/subplanes.py`, `check/girth.cpp` | 59109 edges, girth 5, whole tree |
| Graphs with 62873 and 74175 edges | `check/girth.cpp`, `check/augmented.py` | girth 5; the first contains a graph as in Theorem 6 |
| Everything except Lean in one run | `python3 verify_packet.py` | PACKET VERIFIED |
| Review by a language model of another family | GPT-6.3 Astra | three rounds; all points raised are repaired |

## 3. Primary Artifacts

| Path | Bytes | SHA-256 |
|---|---:|---|
| `CITATION.cff` | `1322` | `2c04bbbba79804fbcb6c7709bebb34217c6c4f0d08a75dd66d1a47d00fbe1310` |
| `LICENSE-CODE` | `1086` | `b21bfeda8dbf771eb46b3fd19cd8eb3ae2106e5a0fc4f283e3705a0ddf06cc5d` |
| `LICENSE-TEXT` | `579` | `fe1534e0bf56c5e2bffe521d1cf5e0ef3fd6796f17a22e9cdafa9589edd91357` |
| `Partial-Moore-Graphs-of-Degree-57.pdf` | `259767` | `e0ca84aa07d84856a6ddf1f031b7d0b0228a072a460d8a765c10afa1b7b338f1` |
| `README.md` | `5189` | `76f903e23ee9b0c0fa116140b7f5794f79bf21328942fa572f94a197631bb865` |
| `RU.md` | `4491` | `d83c13e04aa0a1916ffdb867b63db328c543e79e2417721bb9dac7b922fd93a3` |
| `check/augmented.py` | `1117` | `14dddc624f9a97ac892257bb52045f8ddb17c1f5adf718100750dae84e4991ed` |
| `check/cyclic22.py` | `1167` | `5737b57749e383c8fb13df1f3cd9c13519342d55dec89f9a3032af7e92a56c68` |
| `check/eigenvalues23.cpp` | `4775` | `4d8e480fcf4448b6afaf0c4fe2a82b1cb4a2ac0def50f87c229808cfa39237a4` |
| `check/girth.cpp` | `2183` | `3ed4688fb73cf86a3fc1316ccbbed8c2cb8f546f7966052146ba97a2efcb480e` |
| `check/graphs.py` | `1405` | `b2823c965a9cf884b3f8b15323838c624ff5eae17b3e09dbd1a87f0f1342a617` |
| `check/subplanes.py` | `4178` | `6595d855f89c3c0b507c4b63a808417e90e056a4efb8901042dc6f9597916fba` |
| `check/thirty_branches.py` | `1546` | `b92dd248bca0b4fbff668b38e2a78488a5ababdb4ebf56faab04f420e9865df1` |
| `check/thirty_one_branches.py` | `1459` | `f29d661c7056b20a79bbef0161fef20464cea9f42c873d46dd82edc43d7f3385` |
| `data/cyclic22.txt` | `1325` | `8001e1debc3796eba2cf2549f49222cabe25beb3d91d23cc8047e8922adfd6e4` |
| `data/graph3250_dense.txt` | `690731` | `b98adfbba0e3984e7a3542c623ff2d177a6ea2a522235ce9617a5e388492ed2b` |
| `data/graph3250_with_tree.txt` | `583826` | `db3dce15c50ce03923afb1bbbd310df7a6dc39e50b979c5571d79f7095b46a65` |
| `data/partial23_matchings.txt` | `41275` | `3478c465ddb1254d43e058ac64e6fa0d135cda0cdb76ee7db10b46e63670682d` |
| `lean/PotentialSubgraphs.lean` | `49588` | `b509c2ba5cf3bce71e9e7f214a2a41c952417931504403a81a6c5ba4b23670f1` |
| `lean/PotentialSubgraphs.log` | `342` | `91112c7d49a6aeebe9f1a3def5e213ae9509ee27cf830e5e0457f353134807e5` |
| `lean/PotentialSubgraphs.nanoda.log` | `299` | `89b0bc184b9499188ee5034e9a4df3e2a7d607616671cdd9cfc5cb2d1105fc43` |
| `partial-moore57.typ` | `25841` | `aa41d1570afd6fbe5b760ca309e002d54e51f3f0c79d7087d0ef2f4b8bc3dd79` |
| `verify_packet.py` | `2806` | `77a98cf6fb97464c4024fdeb7140d4c0f694ddcf885b3303ddb8151b3a3404b6` |

## 4. Release & Publication Boundary

Everything in this folder is meant for publication. The search programs are not included.
