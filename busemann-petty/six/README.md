# The sixth problem of Busemann and Petty in high dimensions

**Update, 1 January 2027.** Two later papers of the lab prove the exact inequality for every symmetric convex body: [all-bodies](../all-bodies) in every sufficiently high dimension and [up-to-13](../up-to-13) in dimensions 3 to 13. This note was written before them, and what it says about open cases describes the situation at that time.

Let K be an origin-symmetric convex body in Rⁿ, h its support function and κⱼ the volume of the unit ball Bʲ. In 1956 Busemann and Petty asked which K minimize

max over unit vectors u of h(u) · |K ∩ u^⊥| / |K|.

Up to the factor 1/n this is the share of K filled by the largest cone with a central section as its base and its apex in K. Ellipsoids give the value κₙ₋₁/κₙ and are conjectured to be the only minimizers.

**Theorem 1.** For all n ≥ 2 and all K the quantity is at least (1 − C (log n)^(1/2) n^(−1/4)) · κₙ₋₁/κₙ, with a universal constant C.

**Theorem 2.** There are universal constants c₀ > 0 and N with the following property. If n ≥ N and K lies in an origin-symmetric ellipsoid E with |K| ≥ (1 − c₀)|E|, then the quantity is at least κₙ₋₁/κₙ, with equality only if K is an ellipsoid. The proof takes c₀ = 0.00002.

The proofs are in [paper.pdf](paper.pdf). Theorem 1 rests on a central limit theorem for the inner product of two independent random points of K, Theorem 2 on spherical harmonics and the isoperimetric inequality on the sphere.

## What was known

- For n = 2, ellipses are the only minimizers (Blaschke–Santaló inequality).
- For n = 3, ellipsoids are the only minimizers, proved independently by F. D. Fei ([doi:10.5281/zenodo.25217521](https://doi.org/10.5281/zenodo.25217521), 15 December 2026) and by D. Ryabogin, K. Tatarko, V. Yaskin and A. Zvavitch ([arXiv:2612.37716](https://arxiv.org/abs/2612.37716), 22 December 2026). The latter show that the stronger volume inequality behind both proofs fails for n ≥ 5 even near the ball. Theorem 2 concerns the weaker inequality for the maximum.
- For n ≥ 4, H. Martini, Z. Mustafaev and S. M. Zarbaliev (Aequationes Math. 99, 2025) state the optimality of ellipsoids as a conjecture. On 23 December 2026 A. Koide announced a proof for 4 ≤ n ≤ 11, and for every n ≥ 3 a proof near the ball in a neighbourhood that may depend on n ([doi:10.6084/m9.figshare.35478157](https://doi.org/10.6084/m9.figshare.35478157.v1)); we have read the statements, not checked the proofs. We found no other earlier result beyond constant factors.

For independent isotropic log-concave vectors, [Jiang, Lee and Vempala](https://arxiv.org/abs/1909.13127) conjectured that the inner product divided by √n is within O(n^(−1/2)) of a Gaussian in the Wasserstein distance W₂. Their Theorem 7 together with Klartag's bound already gives O(n^(−1/2+δ)) for every δ > 0. [Tianle Liu](https://arxiv.org/abs/2608.27657) proves the conjecture assuming two estimates of [Brayden Letwin](https://arxiv.org/abs/2607.24164). Either result could replace Proposition 3 in the proof of Theorem 1, with error of order n^(−1/4+δ), or n^(−1/4) given Letwin's estimates. Proposition 3 is an estimate for characteristic functions. It gives the stated rate, has an elementary proof and does not assume log-concavity.

[Shihao Shao](https://arxiv.org/abs/2612.41854) (25 December 2026) announces a solution of Problem 5, where the product is constant in every direction, in every dimension n ≥ 3. His Lemma 2.1 uses the same maximization as Lemma 4 to remove the term of degree two.

## What is new here

Theorem 1 holds for every body: in high dimensions no body beats the ellipsoid by more than a factor that tends to 1. The earlier results of Fei, Ryabogin et al. and Koide concern dimensions 3 to 11, or bodies in a neighbourhood of the ball that may depend on the dimension. The probabilistic estimate behind Theorem 1 was known in a slightly weaker form (Jiang, Lee and Vempala with Klartag's bound) and, assuming Letwin's estimates, in a stronger one (Liu); as far as we know its use for this problem is new. In Theorem 2 the new point is the size of the neighbourhood: it is fixed in terms of volume (c₀) and does not shrink as the dimension grows.

## What remains open

The exact inequality for general bodies is open in every dimension n ≥ 12; for 4 ≤ n ≤ 11 it is announced in Koide's preprint. Theorem 2 covers only bodies that fill all but 0.002 % (c₀ = 0.00002) of some ellipsoid containing them, so a cube, a cylinder or a double cone is not covered. For such bodies Theorem 1 only says that they cannot beat ellipsoids by more than a factor that tends to 1 as n grows. The value of N is not known.

## Check

`python3 check.py` tests some of the constants used in the proofs and looks for counterexamples among bodies of revolution (numpy and scipy, a few seconds). These tests do not prove the theorems.

## Status

The proofs have not been formalized. Claude found and wrote them. Three language models, Google's Gemini 4 Neon, OpenAI's GPT-6.3 and a separate run of Anthropic's Claude Opus 5.5, were each given the full text of an earlier version and asked to break the proofs. None found an error in the proofs, and the present version answers their remarks. No person has refereed the paper.

[Try to beat the circle](https://biosxdelirium.github.io/cone/) lets a general reader play with the problem in the plane, in English and Russian. The source of that page is `page/index.html`.

BIOS × Delirium Research Lab, 1 January 2027
