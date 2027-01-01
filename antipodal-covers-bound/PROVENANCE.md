# PROVENANCE: Covers that cannot exist

- **Work ID:** `antipodal-covers-bound`
- **Discovered / Produced By:** BIOS × Delirium Research Lab, AI-assisted (GPT-6.3 Astra and Claude Opus 5.6)
- **Discovery Date (UTC):** `2027-01-01T10:10:00Z`
- **Verified Date (UTC):** `2027-01-01T10:49:55Z`
- **Verification Class:** `written_proof_model_reviewed`
- **Public Status:** `published: 2027-01-01`

The packet proves a necessary condition for antipodal distance-regular covers of complete graphs with integral least eigenvalue at most -4 and c >= 2, and a stronger one for c = 2. It excludes 47 parameter sets with n <= 1300 that pass the tests of a scan of December 2026. One of them, (66,28,2), already follows from a theorem of Brouwer and Neumaier (1988). No claim of priority is made.

## 1. System Attribution (What Found What)

| Component | Contribution | Date (UTC) | Artifact |
|---|---|---|---|
| GPT-6.3 Astra | the case (4a+1, a+1, 3), Theorems 1 and 2, the finite test, comparison with the literature (three separate sessions) | 2027-01-01 | `covers-bound.typ` |
| Claude Opus 5.6 | the question, line-by-line check of the proofs, this presentation, independent programs in `check` | 2027-01-01 | this folder |

## 2. Verification Checks Passed

| Check | Tool | Verdict |
|---|---|---|
| 27 parameter sets against Theorem 1, 20 against the test of Section 5, exact arithmetic | `check/covers.py` | all excluded |
| The same conditions on a sample of 26 parameter sets of known covers | `check/covers.py` | none excluded |
| Identities of Section 3 on a (17,5,3)-cover | `check/example.py` | rank 51 = 85 - 34, as predicted |
| Everything in one run | `python3 verify_packet.py` | PACKET VERIFIED |
| Blind review | GPT-6.3 Astra, two rounds | accepted in the second round; proofs and all 47 exclusions confirmed in the first |

## 3. Primary Artifacts

| Path | Bytes | SHA-256 |
|---|---:|---|
| `CITATION.cff` | `1228` | `54851bc11fce23e38eaf5edc260e77eb62cef7e06e2801d0283be008b71791a8` |
| `Covers-That-Cannot-Exist.pdf` | `251433` | `98f7263078b934976d499e9625721039fc34d2f55d92165d4b3bc0eec4fbbc26` |
| `LICENSE-CODE` | `1086` | `b21bfeda8dbf771eb46b3fd19cd8eb3ae2106e5a0fc4f283e3705a0ddf06cc5d` |
| `LICENSE-TEXT` | `526` | `76c7e9ab2be6067c5a78f83a9064e130ec4dce8096fa41f9124f8a0baa66446b` |
| `README.md` | `2652` | `220be4363e7a08e9c45fd1180e7773d22e1eb6e29cbd28428c72ae55df8fc9eb` |
| `RU.md` | `3377` | `5935c921cae80d80743e037d1ee99298d6e312aef219b95d95f9a8214c05f4aa` |
| `check/covers.py` | `6607` | `f7a930183961a6b9229ccc5732dbe56df8c695e204fe425e8b7562d9708d6962` |
| `check/example.py` | `2849` | `30a33f3677ee222112dd18fec84e9aeb7137d7146ddac78b07004f87b7321871` |
| `covers-bound.typ` | `23223` | `b5cae02a24764587a43b8a77902f1607f7296b5b9b88f6df0d2f30c24ec023ee` |
| `verify_packet.py` | `1083` | `d99163dee1b59901b5d5f2f7ec122cef18203d55aaf9428d3ccf307b745e602f` |

## 4. Release & Publication Boundary

Everything in this folder is meant for publication.
