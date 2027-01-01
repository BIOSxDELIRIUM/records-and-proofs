# The sixth problem of Busemann and Petty in dimensions up to thirteen

Take a convex body K in n-dimensional space that is symmetric about a point. Cut it by a hyperplane through that point and put a cone on the cut, with its tip in K. How small a share of K can the largest such cone fill? In 1956 Herbert Busemann and Clinton Petty asked which K makes this share as small as possible.

**Theorem.** For 3 ≤ n ≤ 13 and every origin-symmetric convex body K in Rⁿ

max over unit vectors u of h(u) · |K ∩ u^⊥| ≥ (κₙ₋₁/κₙ) · |K|,

and equality holds if and only if K is an ellipsoid. Here h is the support function of K and κⱼ the volume of the unit ball in Rʲ.

The proof is in [paper.pdf](paper.pdf), nineteen pages. Its numerical part consists of 24 certificates in [certificates.json](certificates.json), which a short program checks in exact arithmetic.

## What was known and what is new

- n = 3: F. D. Fei ([doi:10.5281/zenodo.25217521](https://doi.org/10.5281/zenodo.25217521)) and D. Ryabogin, K. Tatarko, V. Yaskin and A. Zvavitch ([arXiv:2612.37716](https://arxiv.org/abs/2612.37716)), December 2026.
- 4 ≤ n ≤ 11: a preprint by A. Koide of 23 December 2026 ([doi:10.6084/m9.figshare.35478157](https://doi.org/10.6084/m9.figshare.35478157)). We know its abstract and have neither read nor checked its proof.
- n = 12 and n = 13: new to our knowledge.

We prove all eleven dimensions in one way, without relying on these works. From dimension five on, the proof uses an entropy estimate from a preprint by S. Shao, who solved the fifth problem of Busemann and Petty in every dimension n ≥ 3 ([arXiv:2612.41854](https://arxiv.org/abs/2612.41854)). That preprint has not been refereed, so Appendix A of the paper proves the estimate in full.

## Check it yourself

```sh
python3 -m pip install python-flint sympy mpmath
python3 verify.py              # a few seconds, ends with ALL PASSED
python3 independent_check.py   # about half a minute
```

The first program is the one the paper relies on. The second was written separately, from the text of the proof alone, by the models that refereed it.

## What is not proved

For large n the same statement is the subject of [all-bodies](../all-bodies), without an explicit bound. Between 14 and that bound the general case remains open to our knowledge.

## How far to trust it

**No mathematician has refereed this proof yet.** OpenAI's GPT-6.3 found the argument and the certificates on 1 January 2027. Two separate runs of Anthropic's Claude Opus 5.5 refereed the notes line by line and wrote their own exact checkers. Claude Opus 5.5 then wrote the paper from these notes, another run of Claude read it from the beginning, and a fresh run of GPT-6.3 read the finished package without knowing its history. The theory, unlike the certificates, is checked only by reading. If you find an error, please open an issue.

BIOS × Delirium Research Lab, 1 January 2027
