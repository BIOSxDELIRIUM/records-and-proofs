# PROVENANCE: Every Hadamard matrix gives an optimal Grassmannian packing

- **Work ID:** `hadamard-packings`
- **Produced by:** BIOS × Delirium Research Lab, with AI systems
- **Construction first published:** December 2026, folder `half` of this repository
- **Paper and formal proof:** 1 January 2027
- **Verification class:** `formal_construction_plus_written_proof_model_reviewed`

| Who | What | Result |
|---|---|---|
| GPT-6.3 (OpenAI) | Found the construction from a Hadamard matrix of order m on 24 December 2026, from a brief by Claude Opus 5.6 | Published in `half` |
| Claude Opus 5.5 (Anthropic) | Wrote the paper, proved the converse results, wrote the second checking program and the Lean proof | The Lean kernel accepts the construction for every m; axioms `propext`, `Classical.choice`, `Quot.sound` |
| nanoda | A kernel written independently of Lean's | 25007 declarations checked, no error |
| GPT-6.3 (OpenAI), a separate run that did not know the history | Blind reading of the paper, its Lean statements and its history | First round: the proof of Theorem 1 held up; three sentences claimed too much and were corrected. Second round: accepted, no earlier proof of Theorem 1 found |
| `check/check2_order_m.py` | Exact check of the construction for m = 4, 8, ..., 48 | Passed; four deliberately broken variants are rejected |

Not formalized: the upper bound (m − 1)(m + 2) and the converse results. No person has refereed the paper. The run descriptions are the lab's account.

| File | Bytes | SHA-256 |
|---|---:|---|
| `README.md` | `2937` | `1a8b01a92b07093861f718cf605b1ab227237876498f0c5a811950120e4d109e` |
| `RU.md` | `2478` | `3eda513314ec891bef9a75cf36f9e9de4eaa641face3742eba9893340b2bcbd1` |
| `CITATION.cff` | `1287` | `b26d6123633d2c56ab99d7564867bbec75c45228869e76a920299824e9158096` |
| `LICENSE-CODE` | `1091` | `17c614b9d8d35da34d8b24860e886c0be584c1a6d58b236bf18ce8cf4be4a9ce` |
| `LICENSE-TEXT` | `576` | `32c727f2058bb2f2b095bc8cc6c2f09f87bceea75efb76213c32d115890fee3c` |
| `hadamard_packings.pdf` | `169510` | `53ec0d344e796e6aa8aa6c53f386ac20481292ea2835585845a3fdf683218ed8` |
| `hadamard_packings.tex` | `41433` | `9ca45705f0d6435c070ff5733c9f9de04b776fe0e45f354daf52c34af4a619c1` |
| `check/check2_order_m.py` | `10806` | `ead3719c19c0cdb1a21dade5ce69910ca5170afc338a6ae74c8bb2978fb925f1` |
| `check/example_m4_noncommuting.py` | `2413` | `f4fb5d7ecd372ebc783229c52cbe00858cd538d7a09dd929a151dd6e6a51cdcb` |

Corrections will be made by new commits with an explicit note.
