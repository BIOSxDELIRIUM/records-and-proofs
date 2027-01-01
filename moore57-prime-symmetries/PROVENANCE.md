# PROVENANCE: Prime symmetries that arithmetic cannot exclude

- **Work ID:** `moore57-prime-symmetries`
- **Discovered / Produced By:** BIOS × Delirium Research Lab, AI-assisted (Claude Opus 5.6)
- **Discovery Date (UTC):** `2027-01-01T20:20:00Z`
- **Verified Date (UTC):** `2027-01-01T20:33:50Z`
- **Verification Class:** `written_proof_model_reviewed`
- **Public Status:** `published: 2027-01-01`

The packet constructs, for each of the six possible prime orders of an automorphism of the missing Moore graph of degree 57, a lattice of rank 3250 with the identity and both parity conditions in (1) and with a symmetry of this order. Under the hypotheses of Theorem 1, including existence of an SRG lattice and the dimension bounds, the discriminant criterion is necessary and sufficient for an SRG lattice with a fixed-point-free symmetry of order p. The existence of the graphs is not decided.

## 1. System Attribution (What Found What)

| Component | Contribution | Date (UTC) | Artifact |
|---|---|---|---|
| Claude Opus 5.6 | both theorems, the local lattices, the text and the program | 2027-01-01 | this folder |
| D. Djematene, A. Kovaľ | the necessary condition for automorphisms of prime order | 2026 | cited in the note |
| M. Mačaj, J. Širáň; Y. Ishida | the possible prime orders and the fixed graphs for the Moore graph | 2010, 2026 | cited in the note |

## 2. Verification Checks Passed

| Check | Tool | Verdict |
|---|---|---|
| Theorem 1 for 1082 pairs (open parameter set, prime): explicit local lattices, axioms, local invariants, product formulas; 1043 constructed, 39 excluded by the condition and not found | `check/prime_symmetries.py` | as stated |
| Theorem 2: 17 rows, multiplicities, determinants, Hasse invariants, the blocks for p = 3 and p = 5, the characters of the fixed graphs | `check/prime_symmetries.py` | as stated |
| The hashes and the program in one run | `python3 verify_packet.py` | PACKET VERIFIED |
| Model review | GPT-6.3 Astra, blind, with its own program; the changed text read in a second run | both theorems confirmed; a wrong comparison modulo 4 in the proof of Lemma 3 found and corrected; wording corrected as requested |

## 3. Primary Artifacts

| Path | Bytes | SHA-256 |
|---|---:|---|
| `CITATION.cff` | `1358` | `9199ccf829e6ef2c2a3c4fedde825e7ed931fd8e443b0ff9efbd7736407224b7` |
| `LICENSE-CODE` | `1086` | `b21bfeda8dbf771eb46b3fd19cd8eb3ae2106e5a0fc4f283e3705a0ddf06cc5d` |
| `LICENSE-TEXT` | `556` | `b9e14faeecb4484d3f48287fcd2507cc9e0d8410f8015975cf9fd165ff1be890` |
| `Prime-Symmetries.pdf` | `288280` | `c93ab73a346fb3e7e4bbeb24b0212701fb8f08cea2c60798164ec905bcef313b` |
| `README.md` | `2938` | `1568e5e4c101fd593f217464bbb1de7ceee022918833429a5a8f4ca3698d7e08` |
| `RU.md` | `3718` | `277d3dd11ba38cdeadeead752051b9ae6f1f2ba7999edcad37bf97bf31331bc7` |
| `check/prime_symmetries.py` | `20994` | `ccce83b69179e729cd8c8a33cd46c058910aa0778c8ef63061df514428d2c07c` |
| `data/open_sets.txt` | `18137` | `729069c609344479134cb2d9be7b5f7c400a373b3515a75ae8a9f182bc69e00b` |
| `prime-symmetries.typ` | `23888` | `f1a39debd7d120ad12de959487e41eb9744dd2fd9b04667c4aaede29a2c60dce` |
| `refs.yml` | `2110` | `760716feaa0f718459fa2fac4fb393e212f8f5ff28fcabc3458cd401f712b2ca` |
| `verify_packet.py` | `929` | `c0bfda345db18823e031e84189e833de31b93c8c8ce6f60d51afb5c5cd49f994` |

## 4. Release & Publication Boundary

Everything in this folder is meant for publication.
