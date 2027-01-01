# PROVENANCE: Greedy and slow

- **Work ID:** `greedy-two-colouring-slow`
- **Discovered / Produced By:** BIOS × Delirium Research Lab, AI-assisted (GPT-6.3 Astra and Claude Opus 5.6)
- **Discovery Date (UTC):** `2027-01-01T11:31:00Z`
- **Verified Date (UTC):** `2027-01-01T11:53:41Z`
- **Verification Class:** `written_proof_model_reviewed`
- **Public Status:** `published: 2027-01-01`

The packet points out that a conjecture of R. Cowen (Problem 19.5 of the 19th British Combinatorial Conference) on the number of steps of the greedy algorithm for two-colourings of graphs is false by a theorem of Papp and Wattenhofer (ISAAC 2019), and gives a simple explicit example with the exact number of steps. No claim of priority is made.

## 1. System Attribution (What Found What)

| Component | Contribution | Date (UTC) | Artifact |
|---|---|---|---|
| GPT-6.3 Astra | choice of the problem, a first counterexample, the construction for one colour at the start; in a separate session as reviewer the connection with Papp and Wattenhofer | 2027-01-01 | `greedy-and-slow.typ` |
| Claude Opus 5.6 | the example of Theorem 2, the proofs in the present form, the program in `check` | 2027-01-01 | this folder |

## 2. Verification Checks Passed

| Check | Tool | Verdict |
|---|---|---|
| Graphs of Theorem 2 for k = 1, 3, 5, eight runs each | `check/greedy.py` | exactly 2k^3+4k^2-2 steps in every run |
| One colour at the start, smallest case | `check/greedy.py` | exactly the predicted number of steps |
| Everything in one run | `python3 verify_packet.py` | PACKET VERIFIED |
| Model review | GPT-6.3 Astra, two rounds | the first round found the earlier theorem of Papp and Wattenhofer and confirmed the example; the rewritten note was accepted |

## 3. Primary Artifacts

| Path | Bytes | SHA-256 |
|---|---:|---|
| `CITATION.cff` | `1125` | `655cffc75bf8e55509e33dbb0ea1847d338f0b62c3ba1768eb97982a949dd8c3` |
| `Greedy-and-Slow.pdf` | `126191` | `eb653ecba9f770df393a9842171378cf65a5a6ea2e9b7578e08caa44e8e81f31` |
| `LICENSE-CODE` | `1086` | `b21bfeda8dbf771eb46b3fd19cd8eb3ae2106e5a0fc4f283e3705a0ddf06cc5d` |
| `LICENSE-TEXT` | `520` | `1945b90a23a073ae89680162f86bca0ade80b5af168ad767befa10ea648e35b8` |
| `README.md` | `1945` | `7af368885ae85710213ea15b3eb99d8619f2d19b9dd9b785ad1d597fe0abc621` |
| `RU.md` | `3726` | `768a80567686a16eefa4c75bb666c7f00b6a9ade278c863cf42f303844ad0357` |
| `check/greedy.py` | `4240` | `2a90c3a78206fba889b624b063da88f00907f6be3b1b6cfe8e3153a277c913b9` |
| `greedy-and-slow.typ` | `12658` | `d8e876620c02a97d4fbe44d500ce5f90d0aa225981a610009fcba6856de7b613` |
| `verify_packet.py` | `1028` | `fbd7b14d3d8be474cbc3bef1a10f29d8c10e296eb4ff8a57a20ff02c2fdaace3` |

## 4. Release & Publication Boundary

Everything in this folder is meant for publication.
