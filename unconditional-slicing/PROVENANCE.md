# PROVENANCE: The sharp slicing inequality for unconditional convex bodies in dimension three

- **Work ID:** `unconditional-slicing`
- **Produced by:** BIOS × Delirium Research Lab; the proofs were found and the paper was written by Anthropic's Claude Opus 5.6
- **Date:** 2 January 2027
- **Verification class:** `computer_assisted_proof_model_reviewed`

| Who | What | Result |
|---|---|---|
| Claude Opus 5.6, two separate runs | Each found a complete proof of the three-dimensional theorem, with different variables, constraints and certificates | The paper presents the first one. The second serves as a check (Remark 5.4) |
| Claude Opus 5.6, other runs | Symmetry in n − 1 coordinates; products of symmetry groups; sections that are diagonal images of one body | Sections 6 and 7 |
| Claude Opus 5.6, referee | Rederived every lemma, redid the algebra, wrote `prop_finite_check.py` from the statement of Proposition 5.3 alone | No error that breaks a theorem. Main repair: the first programs padded floating-point results, the new one rounds outward after every operation |
| Claude Opus 5.6, another instance | Checked Sections 2 to 7 by hand again; wrote a third test of the planar identity (exact), of Lemma 5.1 and of the margin in Proposition 5.3 | Agrees; the largest value found is 5 − 0.0070 |
| Google Gemini 4 Neon | Read the paper and the main program section by section as a hostile referee, twice | No false theorem. It found missing hypotheses, one wrong side remark in the proof of Lemma 6.1 (the corrected proof is shorter) and a wrong normalization in Remark 5.4; all are corrected |
| `code/check_all.sh` | Everything the computer checks, about a minute | ALL CHECKS PASSED |
| `code/check_controls.sh` | Six weakened statements | NOT CERTIFIED, as it must be |
| Search | arXiv, Zenodo, Crossref, 2 January 2027 | No earlier proof of Theorem 1.1 or of Corollary 1.3 found. Partial unconditional cases are due to D. Goel (27 December 2026), who notes that the unconditional case is not settled |

**What is still to be doubted.** No person has refereed the proof, and it is not formalized. Proposition 5.3 has a margin of 0.007 in an inequality between numbers of size 5, and its check relies on correctly rounded double precision arithmetic, not on exact rationals. Theorem 7.1 and Theorem 1.5 use Goel's theorem on bodies with box sections, a preprint that we have not refereed.

**Where to look first.** Lemma 3.3 with Lemma 5.2: there a body becomes six numbers. Then `build_table` and `dead` in `code/prop_finite_check.py`: the direction of every bound.
