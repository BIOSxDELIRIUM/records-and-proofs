# The seventh problem of Busemann and Petty: ellipsoids are asymptotically optimal

Let K be an origin-symmetric convex body in Rⁿ and let ν be its outer normal. In 1956 Busemann and Petty asked which K minimize

J(K) = ∫ over ∂K of dS / |K ∩ ν^⊥|.

In other words: which n-dimensional normed space has the smallest Busemann–Hausdorff area of its unit sphere?

**Theorem.** There is a universal constant C such that J(K) ≥ (1 − C (log n)^(2/3) n^(−1/6)) · J(Bⁿ) for all n ≥ 2 and all K.

The proof is in [paper.pdf](paper.pdf). It uses Busemann's convexity theorem as a calibration and a central limit theorem for the inner product of two independent random points of K.

## What was known

- Ellipsoids are not minimizers for n = 2 (Busemann and Petty, 1956) and for n = 3 (A. Prymak, [arXiv:2612.39407](https://arxiv.org/abs/2612.39407)).
- A. C. Thompson asked in 1996 whether they are minimizers in all sufficiently large dimensions.
- **A stronger result has been reported.** D. Ryabogin, K. Tatarko, V. Yaskin and A. Zvavitch ([arXiv:2612.37716](https://arxiv.org/abs/2612.37716), p. 21) report that A. Chatterjee and V. Iverson proved |K|ⁿ⁻¹ |(IK)°| ≥ (κₙ/κₙ₋₁)ⁿ for n ≥ N with the assistance of a language model. This gives exact optimality of ellipsoids for n ≥ N. The same paper shows that the inequality fails for n = 5, 6 and 7, so in that inequality N must be at least 8. We have not seen a manuscript of Chatterjee and Iverson. The proof here is independent of that work.

For independent isotropic log-concave vectors, [Jiang, Lee and Vempala](https://arxiv.org/abs/1909.13127) conjectured that the inner product divided by √n is within O(n^(−1/2)) of a Gaussian in the Wasserstein distance W₂. Their Theorem 7 together with Klartag's bound already gives O(n^(−1/2+δ)) for every δ > 0. [Tianle Liu](https://arxiv.org/abs/2608.27657) proves the conjecture assuming two estimates of [Brayden Letwin](https://arxiv.org/abs/2607.24164). Either result could replace Proposition 2 in the proof, with error of order n^(−1/6+δ), or n^(−1/6) (log n)^(1/3) given Letwin's estimates. Proposition 2 is an estimate for characteristic functions. It gives the stated rate, has an elementary proof and does not assume log-concavity.

## Check

`python3 check.py` tests the calibration inequality for four polyhedra in R³ and the central limit theorem for four families of bodies (numpy 2 and scipy, about a minute). These tests do not prove the theorem.

## Status

A written proof, not a formal one. Claude found and wrote it. Three language models, Google's Gemini 4 Neon, OpenAI's GPT-6.3 and a separate run of Anthropic's Claude, were each given the full text of an earlier version and asked to break the proof. None found an error in the proof, and the present version answers their remarks. No person has refereed it.

[Every shape has its own π](https://biosxdelirium.github.io/own-pi/) explains the result to a general reader, in English and Russian. The source of that page is `page/index.html`.

BIOS × Delirium Research Lab, 1 January 2027
