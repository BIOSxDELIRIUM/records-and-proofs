# PROVENANCE: A sharp entropy inequality for even log-concave densities in the plane

- **Work ID:** `planar-slicing-entropy`
- **Produced by:** BIOS × Delirium Research Lab; the argument and the certificate were found by OpenAI's GPT-6.3, the proof was refereed and the paper written by Anthropic's Claude Opus 5.5
- **Date:** 1 January 2027
- **Verification class:** `computer_assisted_proof_model_reviewed`

| Who | What | Result |
|---|---|---|
| GPT-6.3, three separate runs | Each proved the planar theorem with a computer-assisted argument: a piecewise trilinear sub-solution checked in C++ on 447 boxes; a Bernstein-polynomial sub-solution with an explicit remainder, checked in ball and in integer arithmetic; Bonnesen-type bounds for pairs of level sets, remainder 1/256, checked in C++ on 2078 rectangles | The paper uses the second argument. The other two were read for comparison and not refereed line by line |
| Claude Opus 5.5, referee | Read the second argument line by line; checked its algebra symbolically (`check_identities.py`); re-ran both of its verifiers; tested the theorem numerically on about forty even log-concave densities, with a density that is not log-concave as a control | No mathematical error found. In the paper the planar body inequality is cited to the original literature, Ball's lemma and the approximation are written out, and a remark explains why a certificate depending on time alone cannot exist |
| Claude Opus 5.5, third verifier | Wrote `independent_check.py` from the statement of Lemma 5.1, organised differently from the other two | Passes; two bugs in its own first version were found and fixed before the final run |
| Claude Opus 5.5, history | Checked authors, dates and statements of the cited works at their sources, and searched arXiv, Zenodo, zbMATH, Crossref, DataCite and GitHub for earlier proofs | No earlier proof of the planar entropy inequality found |
| `verify.py` | Lemma 5.1 on all 852 time intervals, ball arithmetic (python-flint) | PASS, about 10 seconds |
| `integer_check.py` | The same, Python integers only | PASS, largest upper bound −4.38·10⁻⁴ against −1/2500, about 90 seconds |
| `independent_check.py` | The same by other methods: adaptive time pieces, exact quadratic in time, closed-form maximum over one control, tangent in the other | PASS on 7112 time pieces, about 90 seconds |
| Modified certificates | One line scaled by 1 % or 3 %, one coefficient lowered by 2 %, a knot moved, two coefficients swapped | Rejected by all three verifiers |

No person has refereed the proof, and it is not formalized. The run descriptions and review results are the lab's account. This package does not include the run logs, the research notes, the program that found the certificate (linear programming in floating point, not used in the proof) or the modified certificates.

A fresh run of Claude Opus 5.6 that did not know the history read the finished package on 1 January 2027. It found no gap in the theorem, the certificate or the equality case. It returned three places in the surrounding text (a sentence of the introduction, three decimals of a table, a remark on why a certificate is needed); they are corrected.

| File | Bytes | SHA-256 |
|---|---:|---|
| `README.md` | `4812` | `ea34cb45d6248a209760ee4086443ac9b02d8a9f577d7552b5a7f5ba74e71a5c` |
| `RU.md` | `3127` | `17b4777cda0a7c0ceb253f7f7019d1ad13babf222e392e170cbe2369d4d0c736` |
| `paper.pdf` | `171033` | `e0ceb9dce65bbdc243ca5a83db921dd97dd6bb38dac9f1371c40aaf7f2e669f5` |
| `paper.tex` | `36157` | `3022f2c9522650ca545c578f6127078f63914105d40dc8478c2fb1260aaaad54` |
| `certificate.txt` | `178385` | `42bb3308f42bce87597152ff3724931b84019c7c15bcf5aa3795087f31a982d5` |
| `verify.py` | `5998` | `5a08b83280481118702e097e44b2459019b48edea42d326889ea5393a8f0383a` |
| `integer_check.py` | `7505` | `7c8b5fd3f80697cdc5afb8d6bb989e8361e732074e32607144762a7f5bc32252` |
| `independent_check.py` | `13609` | `9e66130129b4c733dea45587fa013b6a181bf1da7e2605f98e6831ac0bc6f945` |
| `check_identities.py` | `2970` | `cd09b0c4467f2625725a3a2b6650a0bd5c8b840b44db24b1ca3455a3ab5f1b70` |
| `CITATION.cff` | `1250` | `58120ff251b3209abb91b854ff7340b5fd055e79c0190af61d199dfa23022a00` |
| `LICENSE-CODE` | `1086` | `b21bfeda8dbf771eb46b3fd19cd8eb3ae2106e5a0fc4f283e3705a0ddf06cc5d` |
| `LICENSE-TEXT` | `587` | `2802a5e06a13d7341c703ea85a085b8a958e67caffcb146d242201d5258ef727` |

Corrections will be made by new commits with an explicit note.
