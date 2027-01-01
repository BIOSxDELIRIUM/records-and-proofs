# PROVENANCE: The exact reach of arithmetic conditions for strongly regular graphs

- **Work ID:** `srg-arithmetic-exact-reach`
- **Discovered / Produced By:** BIOS × Delirium Research Lab, AI-assisted (Claude Opus 5.6)
- **Discovery Date (UTC):** `2027-01-01T19:50:00Z`
- **Verified Date (UTC):** `2027-01-01T20:22:14Z`
- **Verification Class:** `written_proof_model_reviewed`
- **Public Status:** `published: 2027-01-01`

The packet determines exactly when the identities and parities of a strongly regular graph can be realised on a positive definite unimodular lattice in place of Z^v: if and only if -1 is not a square modulo the difference of the eigenvalues or one congruence modulo 4 holds (multiplicities at least 6 and v at least 17). All 1221 open pairs of Brouwer's table with integral eigenvalues have such a lattice. The existence of the graphs is not decided.

## 1. System Attribution (What Found What)

| Component | Contribution | Date (UTC) | Artifact |
|---|---|---|---|
| Claude Opus 5.6 | the converse (local lattices, gluing), the local form of the necessary condition, the text and the program | 2027-01-01 | this folder |
| D. Obata, D. Djematene, A. Kovaľ, D. Plummer | necessary conditions of this kind and the exclusion of 77 pairs of the table | 2026 | cited in the note |
| A. E. Brouwer | the table of parameters | read on 2027-01-01 | `data/brouwer_integral.txt` (numbers and status only) |

## 2. Verification Checks Passed

| Check | Tool | Verdict |
|---|---|---|
| The congruence for all 2124 pairs with integral eigenvalues and for the complements | `check/exact_reach.py` | fails for 77 pairs, all marked nonexistent; holds for all 632 existing and all 1221 open pairs |
| Local lattices at all primes dividing 2dv for the 1221 open pairs and (3250,57,0,1): axioms, unimodularity, local invariants, product formula, in exact fractions | `check/exact_reach.py` | all constructed |
| The hashes and the program in one run | `python3 verify_packet.py` | PACKET VERIFIED |
| Model review | GPT-6.3 Astra, blind, with its own program; the changed lines read in a second run | proofs confirmed, no gap found; wording corrected as requested |

## 3. Primary Artifacts

| Path | Bytes | SHA-256 |
|---|---:|---|
| `CITATION.cff` | `1372` | `af71ea2182bd5ad882bb58935be6667267cdc976edd7543559e4db3f1500bef0` |
| `Exact-Reach-SRG.pdf` | `288820` | `7c115c1fa422ad2c84b90c9e81ac1531a42c4c1bbc4cad656cce489674c9638d` |
| `LICENSE-CODE` | `1086` | `b21bfeda8dbf771eb46b3fd19cd8eb3ae2106e5a0fc4f283e3705a0ddf06cc5d` |
| `LICENSE-TEXT` | `554` | `26070281080812df1456449064bbe9c69e4368a1a9737755fd5e5dad5ca98885` |
| `README.md` | `2915` | `fcef0520f34d86b8629a5ac01fe58c085b67e589396f2158056045c59f9ea7b2` |
| `RU.md` | `4051` | `b31c7ffcffd5d569f94fcc6b8f86203633d2191948e4670edd157c428c84d869` |
| `check/exact_reach.py` | `14972` | `65110aacef2f66bbe7f1d7521eec7635fd7ccfb6613c9363eb0cd09fce41d6d0` |
| `data/brouwer_integral.txt` | `42486` | `5869bbf64a159d9e7fff9fb7cd28a1f64bfe3a3aa9d41f9b7c3f1789e6f7b83e` |
| `exact-reach-srg.typ` | `25327` | `91813122103b59735deeb6204826550e986f9d0045aef315d6dfc9b543591cc3` |
| `refs.yml` | `1673` | `23de542695cea6f8c278317b16429381675d1a66b0542ce106ab1a382f3df678` |
| `verify_packet.py` | `946` | `2e17f7675b4a1faaac704f276ce0a251b2872535aeee5e4adb519efcf126d535` |

## 4. Release & Publication Boundary

Everything in this folder is meant for publication.
