# PROVENANCE: What arithmetic can exclude for distance-regular graphs

- **Work ID:** `drg-arithmetic-exact`
- **Discovered / Produced By:** BIOS × Delirium Research Lab, AI-assisted (Claude Opus 5.6)
- **Discovery Date (UTC):** `2027-01-02T04:00:00Z`
- **Verified Date (UTC):** `2027-01-02T09:20:40Z`
- **Verification Class:** `written_proof_model_reviewed`
- **Public Status:** `published: 2027-01-02`

The packet gives an exact procedure that decides, for every symmetric association scheme with integral eigenvalues, whether a positive definite unimodular lattice with the identities and parities of the scheme exists, and runs it on the 445 arrays with integral eigenvalues of diameter 3 and 4 in the tables of Brouwer, Cohen and Neumaier: exactly 12 have no such lattice, and each of them was already known not to exist. The existence of the other graphs is not decided.

## 1. System Attribution (What Found What)

| Component | Contribution | Date (UTC) | Artifact |
|---|---|---|---|
| Claude Opus 5.6 | the enlargement procedure and its proof, the local-global step, the text and the programs | 2027-01-02 | this folder |
| Claude Opus 5.5 | the reduction of association schemes to local lattices and a first program, used for comparison | 2027-01-01 | used for comparison only |
| Gemini 4 Neon | the independent certificate checker `check/check_certs.py`, written from a specification; the reading of the proofs | 2027-01-02 | `check/check_certs.py` |
| D. Plummer, A. Kovaľ; A. E. Brouwer | the 2-adic test; the tables and the list of nonexistent arrays | 2026; 1989–2027 | cited in the note; `data/bcn_arrays.txt` (numbers only) |

## 2. Verification Checks Passed

| Check | Tool | Verdict |
|---|---|---|
| All 445 arrays with integral eigenvalues in the tables: decision by `check/exact.py`; every certificate (local scheme lattices at the relevant primes) verified with explicit matrices | `check/exact.py` | 433 certificates, 12 excluded, each of the 12 known not to exist |
| The 433 certificates checked again by an independent program written by another model family | `check/check_certs.py` | 433 of 433 accepted |
| Modified certificates | both checkers | 179 of 180 rejected by both; the same remaining one is again valid |
| The computation at 2 for {27,16,9;1,3,12}, repeated by a separate program in PARI/GP | `check/drg27_local.gp` | the same 128 of the 4096 choices as `check/exact.py`, each verified |
| Positive control: 224 known distance-regular graphs with integral eigenvalues | `check/exact.py` | a lattice for all 224 |
| Comparison with an earlier, separate program of ours (2-adic test and explicit gluing) on the arrays it decides | earlier program | no difference |
| The hashes and the program in one run | `python3 verify_packet.py` | PACKET VERIFIED |
| Model review | Gemini 4 Neon, blind, the proofs in parts, the claims of the note and the PARI/GP check; the rewritten passages read again | proofs confirmed after two corrections in Section 4; wording corrected as requested; PARI/GP program accepted |

## 3. Primary Artifacts

| Path | Bytes | SHA-256 |
|---|---:|---|
| `CITATION.cff` | `1345` | `e7815413ff0fc95240dd4d188805621e79dc0ad4fc21bfc198fa8614d969847a` |
| `DRG-Arithmetic.pdf` | `204748` | `ad6ae71a9da2adc9677704d356f71bf19063f113247750e964878910e43fcefa` |
| `LICENSE-CODE` | `1086` | `b21bfeda8dbf771eb46b3fd19cd8eb3ae2106e5a0fc4f283e3705a0ddf06cc5d` |
| `LICENSE-TEXT` | `586` | `111e02233901f2efb20e1e756728c144753c6163c3a847149c7e2416d39dcabc` |
| `README.md` | `3326` | `53cc119ae9f2fcc458948d090afd76c5182c581a8be04c344399c7943d22d013` |
| `RU.md` | `3912` | `94aa8db98f498263e6bc329723513618a78e0daec93f0ec6e3d1a7319e326843` |
| `check/check_certs.py` | `24492` | `fe273d1a46336ce37fbc04bb7491c742e91e31c483bfc6387031cd46264f318d` |
| `check/decide_sample.py` | `1487` | `46ee76f9310afdd911d58b15ef7689e0fd86dd962968082f80f6735ea96f80a0` |
| `check/drg27_local.gp` | `8077` | `70284b19e6481dc9b51111924b87577c05bdb55d95030bc95ba24637299d48fc` |
| `check/exact.py` | `22410` | `23fb752ee20fc3fadb9b0a143024a82d06e8bde6c09fe2894bad4ca54ad3eedf` |
| `check/padic.py` | `2833` | `070ca732add109bc68a03d77dde08a25047abbf152f4bf144e8fb3f33fac24fd` |
| `check/verify_certs.py` | `820` | `891a5d908252739f839b2c0e61920849480437d4ab8ca0ed05ecdd827aafb7ac` |
| `data/README.md` | `905` | `32bd7fc78579854c6f8d2d808c95778209e3ed0f001bafc320d8ab5d5a3e22c0` |
| `data/bcn_arrays.txt` | `36801` | `f80ffab2f8d3867ef4b3f667d5467748f0678d741628c3f7bf0a9fbbf463461a` |
| `data/certificates.jsonl` | `678193` | `732f242d8bf47c1f1be742e07cc87dafbc0d41feb6b173f14679201aaf43908f` |
| `data/drg27_local.txt` | `4378` | `82fd7bdc624a76ae019cab232a8b5703c8718aeee6a6e21360ddb8faff1c0693` |
| `data/results.tsv` | `12571` | `d61d59b1e7131b80462f9123f5c77d568fefdd1982c6c01df524c36ed1b8773c` |
| `drg-arithmetic.typ` | `15903` | `102a6d43c5923a7a133aed76168c1607cc6585fae9546b9ab35b575e1213bb9f` |
| `refs.yml` | `1258` | `8230392107536d627bc2baa6377b035c71ce974cff92cea6bda6d9dde038353c` |
| `verify_packet.py` | `1264` | `6dfa1602dd5b71d12a3ba2d11e858e7fffe875b2985218071c8244bfa93f98f5` |

## 4. Release & Publication Boundary

Everything in this folder is meant for publication.
