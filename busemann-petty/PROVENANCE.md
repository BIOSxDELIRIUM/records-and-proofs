# PROVENANCE — The sixth and seventh problems of Busemann and Petty in high dimensions

The attribution, review and release history below covers the original two notes in [six](six) and [seven](seven). For the later proofs see [all-bodies/PROVENANCE.md](all-bodies/PROVENANCE.md) and [up-to-13/PROVENANCE.md](up-to-13/PROVENANCE.md).

- **Work ID:** `busemann-petty-high-dimensions`
- **Location:** `BIOSxDELIRIUM/records-and-proofs/busemann-petty`
- **Discovered / Produced By:** BIOS × Delirium Research Lab; the proofs were found and written by Anthropic's Claude Opus 5.6
- **Discovery Date (UTC):** `2026-12-31T20:31:00Z`
- **Verified Date (UTC):** `2027-01-01T03:51:19Z`
- **Verification Class:** `written_proof_model_reviewed`
- **Public Status:** `staged_for_live_release`

The original two notes are written proofs in English, not formal ones. Language models reviewed them; no person has. The programs test constants and look for counterexamples; they do not prove the theorems.

## 1. System Attribution (What Found What)

| System Component / Model / Lane | Contribution | Date (UTC) | Primary Artifact |
|---|---|---|---|
| Claude Opus 5.6 (Anthropic) | Found and wrote both proofs, the programs and the pages for general readers | `2026-12-31T20:31:00Z` | `six/paper.tex, seven/paper.tex` |
| Gemini 4 Neon (Google) | Read the full text of both proofs with the task of breaking them; no error found | `2026-12-31T20:47:00Z` | `six/paper.tex, seven/paper.tex` |
| Claude Opus 5.5 (Anthropic), separate run | Refereed the sixth problem line by line and wrote its own numerical tests; no error found, 11 corrections of the text | `2027-01-01T02:13:00Z` | `six/paper.tex` |
| Claude (Anthropic), separate run | Refereed an earlier version of the seventh problem; no gap found; suggested the better exponent | `2026-12-31T20:10:00Z` | `seven/paper.tex` |
| GPT-6.3 (OpenAI) | Refereed both problems and revised the text of the sixth; no error found; asked for credit to Jiang, Lee and Vempala, Letwin, Liu and Shao | `2027-01-01T02:36:00Z` | `six/paper.tex, seven/paper.tex` |
| Claude (Anthropic), separate run | Final reading of the revised sixth paper; found that Koide's preprint of 23 December 2026 was missing and that three statements about the scope were wrong; all corrected | `2027-01-01T03:13:47Z` | `six/paper.tex, six/README.md` |
| GPT-6.3 (OpenAI), separate runs | Blind verification of the whole package before release. Two rounds returned it with corrections: sentences on the pages that claimed more than is proved, one remark of the sixth paper and the description of the seventh problem. The next round accepted it | `2027-01-01T03:51:19Z` | `all files` |
| Claude Opus 5.6 (Anthropic) | Brought the page for general readers and the README of the first note in line with the later papers all-bodies and up-to-13. GPT-6.3 compared the new sentences with the statements of the theorems | `2027-01-01T14:37:36Z` | `six/page/index.html, six/README.md, CITATION.cff` |

## 2. Verification Checks Passed

| Check | Tool / Kernel / Oracle | Verdict | Receipt / Log |
|---|---|---|---|
| Three language models asked to break the sixth problem's proofs (earlier version) | Gemini 4 Neon, Claude Opus 5.5, GPT-6.3 | No error found | `six/README.md, Status` |
| Three language models asked to break the seventh problem's proof (earlier version) | Gemini 4 Neon, Claude, GPT-6.3 | No error found | `seven/README.md, Status` |
| Constants of the sixth problem and search for counterexamples among bodies of revolution | six/check.py, Python 3.12, numpy, scipy | 11 of 11 passed | `six/check.py` |
| Calibration inequality and central limit theorem of the seventh problem | seven/check.py, Python 3.12, numpy, scipy | 8 of 8 passed | `seven/check.py` |
| Independent numerical tests by the referee of the sixth problem (not included here) | Python, numpy, scipy | 38 of 38 passed, no body below the ball | `kept by the lab` |
| Search for earlier work, updated 1 January 2027 | arXiv, zbMATH, Crossref, DataCite, GitHub, web | n = 3 and 4 ≤ n ≤ 11 credited to others; no other overlap found | `six/README.md, What was known` |
| Blind verification of the package: public texts against the theorems and the sources, both programs, PDFs, hashes | GPT-6.3, read-only | Accepted after two rounds of corrections | `kept by the lab` |
| Secrets and private data | gitleaks dir --redact | None found | `release gate` |

## 3. Primary Artifacts

| Relative Path | Bytes | SHA-256 |
|---|---:|---|
| `README.md` | `3810` | `6d35303d55b9e5aadc07ceb06f08c1c74f4eeceb274c24efc70ff0f49b3721e5` |
| `CITATION.cff` | `1042` | `ac3f5ef71383c653f2e9657697ab7658df03973fc6b0dc3ed0426ebb377ea245` |
| `LICENSE-CODE` | `1091` | `17c614b9d8d35da34d8b24860e886c0be584c1a6d58b236bf18ce8cf4be4a9ce` |
| `LICENSE-TEXT` | `576` | `32c727f2058bb2f2b095bc8cc6c2f09f87bceea75efb76213c32d115890fee3c` |
| `six/README.md` | `5593` | `bc417421c3e746e4a8245780b69517de6774f5530376abd6d04ec1ba8733195f` |
| `six/paper.tex` | `31520` | `e3f84da37d3a720648fd84f33b5579e2284d4d8df3a0be09da0330bdda5699dc` |
| `six/paper.pdf` | `138555` | `c95d5fa99e1dc6675c04d1891d2d6124a58eb2d92f229acd3a448eeed1125319` |
| `six/check.py` | `5167` | `90b6a5c7cc871d64e533bb6bafb925b3b3038db910b6f32379673a30afa75a98` |
| `six/page/index.html` | `25591` | `f2080e27704e41f97b6cbdc2fcd97c1200e7e7a44eb59fcf1aeda753ea00e04d` |
| `seven/README.md` | `3117` | `99969f6d306e0c3dc0b7c24478c909fb5c0055de7857dec18a95865337a418e4` |
| `seven/paper.tex` | `19000` | `3cbf1d0f66ff72d45fa578af47e0d73b2baa5afdc4757bc2eac423d254948a69` |
| `seven/paper.pdf` | `99547` | `4ec3c3a8e8eb6e23e87e22f7d4bc83656d5d54341a9704002537f6ee4385e3bc` |
| `seven/check.py` | `4878` | `ec8bd2d2675122f3e9bed6bcc0203c5be351556538add3d84d9ec610415c0749` |
| `seven/page/index.html` | `24900` | `066a2c534268376fa871851631bd60fde429b00010132ee8a89b36ee369e6205` |

## 4. Release & Publication Boundary

Approved for the public repository of the lab. Not submitted to a journal or to arXiv. Corrections will be made by new commits with an explicit note.
