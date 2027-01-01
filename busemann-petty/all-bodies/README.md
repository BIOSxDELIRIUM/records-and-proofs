# The sixth problem of Busemann and Petty: all symmetric bodies in high dimensions

Take a convex body K in n-dimensional space that is symmetric about a point. Cut it by a hyperplane through that point and put a cone on the cut, with its tip in K. How small a share of K can the largest such cone fill? In 1956 Herbert Busemann and Clinton Petty asked which K makes this share as small as possible.

**Theorem.** There is an absolute integer N such that for every n ≥ N and every origin-symmetric convex body K in Rⁿ

max over unit vectors u of h(u) · |K ∩ u^⊥| ≥ (κₙ₋₁/κₙ) · |K|,

and equality holds if and only if K is an ellipsoid. Here h is the support function of K and κⱼ the volume of the unit ball in Rʲ.

So in every sufficiently high dimension the answer is the ellipsoid, and nothing but the ellipsoid. The proof is in [paper.pdf](paper.pdf), ten pages.

## What is not proved

The proof gives no value of N. Our companion paper [up-to-13](../up-to-13) settles 3 ≤ n ≤ 13. To our knowledge the general case remains open for 14 ≤ n < N. We have not checked the proofs in Koide's preprint listed below.

## What was known

- n = 2: ellipses (Blaschke–Santaló inequality).
- n = 3: ellipsoids, in two preprints of December 2026 by F. D. Fei ([doi:10.5281/zenodo.25217521](https://doi.org/10.5281/zenodo.25217521)) and by D. Ryabogin, K. Tatarko, V. Yaskin and A. Zvavitch ([arXiv:2612.37716](https://arxiv.org/abs/2612.37716)).
- The full result for 4 ≤ n ≤ 11 and strict local minimality of the ball up to linear maps for each n ≥ 3: a preprint by A. Koide of 23 December 2026 ([doi:10.6084/m9.figshare.35478157](https://doi.org/10.6084/m9.figshare.35478157)).
- Large n: our earlier paper in [six](../six) proved that ellipsoids are asymptotically optimal and that the exact inequality holds for bodies contained in an origin-centred ellipsoid and occupying at least 99.998% of its volume. The present paper removes that condition.

The proof leans on two deep published theorems: the solution of the slicing problem by Klartag and Lehec, and Klartag's bound for the Poincaré constant of log-concave measures.

## How far to trust it

This is a written proof, not a formal one, and **no mathematician has refereed it yet**. It was found on 1 January 2027 by OpenAI's GPT-6.3: five separate runs were given our earlier note and the place where it stopped. Four of them wrote complete proofs along different routes, and the fifth reported finding no counterexample among the examples it tested in dimensions as high as 10,000. The paper follows one route. Checked so far, each time with the task of finding an error:

- the four proofs, by four fresh runs of GPT-6.3;
- one of them and then the final text, line by line, by Anthropic's Claude Opus 5.5;
- the final text, by Google's Gemini 4 Neon.

None found an error. If you find one, please open an issue.

`python3 check.py` tests the main estimates numerically in under a minute (numpy, scipy). It does not prove anything.

BIOS × Delirium Research Lab, 1 January 2027
