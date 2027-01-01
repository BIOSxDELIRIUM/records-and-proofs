# Even log-concave laws in the plane: the parallelogram has the least entropy

Throw a random point into the plane by some rule that is symmetric about the origin and log-concave: uniformly in a hexagon or a disc, by a Gaussian bell, by the density e^(−|x|−|y|), or anything in between. Fix the spread of the point, its covariance matrix. How small can its entropy, the measure of how unpredictable it is, then be?

**Theorem.** For every even log-concave probability density f on R²

h(f) ≥ log 12 + ½ log det Cov(f),

and equality holds if and only if f is the uniform density on a parallelogram centred at the origin. Moreover

h(f) − log 12 − ½ log det Cov(f) ≥ (h(f) + log ‖f‖∞) / (1250 e),

where h(f) + log ‖f‖∞ ≥ 0 vanishes exactly for uniform densities.

The proof is in [paper.pdf](paper.pdf), ten pages. Its numerical part is one certificate, [certificate.txt](certificate.txt): a function that is piecewise linear in time and polynomial in two further variables, given by 853 lines of integers. Three programs check it.

## What was known and what is new

- For uniform densities the statement is the planar case of the conjecture that the cube has the largest isotropic constant among origin-symmetric convex bodies. In the plane this is a theorem of T. Bisztriczky and K. Böröczky (Mathematika, 2001); the equality case is in S. Campi and P. Gronchi (Mathematika, 2002) and C. Saroglou (Canad. J. Math., 2010).
- The entropy form for all even log-concave densities in Rⁿ is Conjecture 4(ii) of M. Fradelizi and F. Marín Sola ([arXiv:2406.07406](https://arxiv.org/abs/2406.07406), 2024). In dimension one it is a theorem of M. Madiman, P. Nayar and T. Tkocz (IEEE Trans. Inform. Theory, 2021).
- The planar entropy form does not follow from the planar body case by known arguments: the known reductions need bodies in every dimension n + m (Fradelizi and Marín Sola) or in dimension n + 11 (D. Goel, [doi:10.5281/zenodo.25697686](https://doi.org/10.5281/zenodo.25697686), December 2026).
- Recent related results: the non-symmetric analogue with the simplex (OpenAI, 5 October 2026, [github.com/openai/math](https://github.com/openai/math)); the even bound with 1.2296 per dimension in place of ½ log 12 ≈ 1.2425 (S. Shao, [arXiv:2612.41854](https://arxiv.org/abs/2612.41854)); the entropy form near the cube (D. Goel, Zenodo, December 2026).
- By its abstract, a note of D. Goel of 28 December 2026 ([doi:10.5281/zenodo.25707035](https://doi.org/10.5281/zenodo.25707035)) has the entropy form for bodies with parallelepiped sections centred on a line and a log-concave weight along the axis; in the plane this is a special case of the theorem.
- New to our knowledge: the planar entropy form, with its equality case and an explicit remainder. A search of arXiv, Zenodo, zbMATH, Crossref, DataCite and GitHub on 1 January 2027 found no earlier proof.

## Check it yourself

```sh
python3 -m pip install python-flint sympy
python3 verify.py              # ball arithmetic, about 10 seconds, ends with PASS
python3 integer_check.py       # Python integers only, about a minute and a half
python3 independent_check.py   # ball arithmetic, about a minute and a half
python3 check_identities.py    # sympy, a few seconds: the algebra of Sections 4 and 7
```

All three verifiers check the inequality of Lemma 5.1 on the 852 time intervals of the certificate and stop with an error on the first failure. The first two were written together with the certificate. The third was written separately, from the statement of the lemma, by the model that refereed the proof; it treats time, the gain term and the two control variables differently (Section 7 of the paper). All three reject each of five modified certificates: one line scaled by 1 % or by 3 %, one coefficient lowered by 2 %, a knot moved, two coefficients swapped.

## What is not proved

- The entropy form in dimension three and higher, and the body case in dimension three, remain open.
- The constant 1/(1250 e) in the remainder is certainly not optimal.
- We could not remove the computer from the proof. Section 8 of the paper explains why the simplest sub-solutions do not exist.

## How far to trust it

**No mathematician has refereed this proof yet.** OpenAI's GPT-6.3 found the argument and the certificate on 1 January 2027, in one of three separate runs that proved the theorem in three different ways. Anthropic's Claude Opus 5.5 refereed this argument line by line, checked its algebra symbolically, tested the theorem numerically on about forty densities, wrote the third verifier and wrote the paper. This was a single refereeing pass. The theory, unlike the certificate, is checked only by reading. If you find an error, please open an issue.

BIOS × Delirium Research Lab, 1 January 2027
