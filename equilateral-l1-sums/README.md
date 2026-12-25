# Equilateral sets in the ℓ₁ sum of two Euclidean spaces

Let E^a ⊕₁ E^b be the space R^a × R^b with the norm ‖(x,y)‖ = |x| + |y|, where |·| is the Euclidean length. A set is equilateral if all distances between its points are equal.

**Theorem.** For all a, b ≥ 1 the space E^a ⊕₁ E^b contains a + b + 1 points with all distances equal to 1.

Petty conjectured in 1971 that every normed space of dimension n contains n + 1 equidistant points. The conjecture is open in general. The theorem says that it holds for all sums E^a ⊕₁ E^b.

## What was known

- C. M. Petty studied the case a = 1; the inequality is easy there.
- Roman Karasev asked about general a and b, hoping for a counterexample to the conjecture (personal communication, reported by K. Swanepoel, [arXiv:1702.00066](https://arxiv.org/abs/1702.00066), Section 3).
- Aaron Lin ([arXiv:1811.04783](https://arxiv.org/abs/1811.04783), Beitr. Algebra Geom. 61 (2020), 151–155) proved it for a ≤ b if a ≤ 27, or b ≥ a² + a, or b ≡ 0, 1, a (mod a + 1), and whenever a certain inequality holds. He used regular simplices of two sizes. The smallest cases he left open are (28,40) and (29,39). By our count his inequality leaves 4582 pairs with a ≤ 100 open.
- Adrián Vázquez Velasco (manuscript of 17 December 2026, [kiwi-math-slopdrop](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/540d5820e06f6b2a1f684637407c94cf365247b9/results/discrete-geometry-and-tilings/s1090-karasev-petty-block-norms/PROOF.md)) proved it for all sufficiently large a + b, with random Fourier series and a fixed-point argument, and exactly for some infinite families. We learned of this work on 25 December 2026, after our proof was public. The proof below is independent of it and covers every pair (a,b).

The proof below does not use Lin's result, but Lemmas 1 and 2 extend his construction. The new ingredient is a third kind of building block besides the two simplices.

## Building blocks

For q ≥ 1 let Q_q = √((q-1)/(2q)); this is the radius of a regular simplex with q vertices and edge 1. Put σ_q = 1 - √2·Q_q = 1 - √(1 - 1/q).

A **block (k,β) of radius Q_q** consists of k + β points (x_i, y_i) in R^(k-1) × R^β with all distances 1, such that |y_i| = Q_q for all i and |x_i| = R for all i, where R < σ_q/√2.

A regular simplex with q vertices is a block (1, q-1) of radius Q_q with R = 0.

**Lemma 1.** Let B_1, ..., B_m be blocks (k_i, β_i) of the same radius Q_q with Σk_i = a + 1 and Σβ_i = b. Then E^a ⊕₁ E^b contains a + b + 1 points with all distances 1.

*Proof.* Let R_i be the number R of B_i and w_i = σ_q²/2 - R_i² > 0. The points c_i = √w_i·e_i in R^m satisfy |c_i - c_j|² = w_i + w_j for i ≠ j and lie in the affine hyperplane Σ_i x_i/√w_i = 1, which is a copy of R^(m-1). Put the blocks into pairwise orthogonal subspaces of R^b, and into pairwise orthogonal subspaces of R^(a+1-m), since Σ(k_i - 1) = a + 1 - m. Replace the point (x,y) of B_i by ((x, c_i), y). Distances inside a block stay 1. For points of different blocks B_i and B_j the first parts have the squared distance R_i² + R_j² + w_i + w_j = σ_q², and the second parts have the squared distance 2Q_q². The sum of the distances is σ_q + √2·Q_q = 1. ∎

**Lemma 2.** Lemma 1 remains true if we add s simplices with q + 1 vertices, that is, if Σk_i + s = a + 1 and Σβ_i + sq = b, provided m ≥ 1, q ≥ 2 and 1 ≤ s ≤ 2q²(1 - 1/q)^(3/2). This allows s ≤ 2 for q = 2 and s ≤ 9 for q ≥ 3.

*Proof.* Again put all blocks and simplices into orthogonal subspaces of R^b. Let c_i, i ≤ m, be as before, and let d_1, ..., d_s be the points √w'·e_j in R^s with w' = σ_{q+1}²/2. The affine hull of the c_i has the distance √η from 0, where η = 1/Σ(1/w_i); let c be its point nearest to 0. Then |c_i - c|² = w_i - η. In the same way |d_j - d|² = w' - η' with η' = w'/s. Put the points c_i - c into R^(m-1), the points d_j - d into R^(s-1), both orthogonal to each other, and shift the second set by h along one more axis. The dimension needed is Σ(k_i - 1) + (m-1) + (s-1) + 1 = a.

Distances inside the two groups are 1 as in Lemma 1. A point of B_i and a point of the j-th simplex have first parts with the squared distance

R_i² + (w_i - η) + (w' - η') + h² = σ_q²/2 + σ_{q+1}²/2 - η - η' + h²,

and second parts with the distance √(Q_q² + Q_{q+1}²). So we need h² = γ² - σ_q²/2 - σ_{q+1}²/2 + η + η' with γ = 1 - √(Q_q² + Q_{q+1}²), and we have to show that the right side is not negative.

Let g(u) = (1 - √u)², A = 1 - 1/q and B = 1 - 1/(q+1). Then σ_q² = g(A), σ_{q+1}² = g(B) and γ² = g((A+B)/2). Since g''(u) = u^(-3/2)/2 is decreasing,

(g(A) + g(B))/2 - g((A+B)/2) ≤ (B-A)²/8 · g''(A) = (1 - 1/q)^(-3/2) / (16q²(q+1)²).

On the other hand σ_{q+1} > 1/(2(q+1)), so η' = σ_{q+1}²/(2s) > 1/(8s(q+1)²). This is at least the bound above if s ≤ 2q²(1 - 1/q)^(3/2). The value of the last expression is 2.82... for q = 2 and 9.79... for q = 3, and it increases with q. ∎

**Lemma 3.** For every q ≥ 3 there is a block (4, 4q) of radius Q_q.

**Lemma 4.** There are blocks (3,5) and (5,10) of radius Q_2 = 1/2.

Lemmas 3 and 4 are proved below with a computation in interval arithmetic.

## Proof of the theorem

By symmetry let a ≤ b.

*Case b = a.* Take the pairs ((v_i, 0), ±e_i/2), i = 1, ..., a, where the v_i are the vertices of a regular simplex with centre 0 and edge σ_2 = 1 - 1/√2 in R^(a-1), and one point ((0,h), 0) with |v_i|² + h² = 1/4. This is possible because |v_i| < σ_2/√2 < 1/2. (This case is due to Lin.)

*Case b > a.* Write b = (q-1)(a+1) + r with q ≥ 2 and 0 ≤ r ≤ a. If all k add up to a + 1 and the blocks are simplices with q vertices, we get b = (q-1)(a+1). Every other block brings a gain, and we need the total gain r:

| block | k | β - (q-1)k |
|---|---|---|
| simplex with q vertices | 1 | 0 |
| simplex with q + 1 vertices (at most 2 for q = 2, at most 3 for q ≥ 3) | 1 | 1 |
| (4,4q), q ≥ 3 | 4 | 4 |
| (3,5), q = 2 | 3 | 2 |
| (5,10), q = 2 | 5 | 5 |

- q ≥ 3: write r = 4j + s with 0 ≤ s ≤ 3. Take j blocks (4,4q), s simplices with q + 1 vertices and a + 1 - r simplices with q vertices.
- q = 2 and r = 5j + s with 0 ≤ s ≤ 2: take j blocks (5,10), s triangles and a + 1 - r pairs.
- q = 2 and r = 5j + s with 3 ≤ s ≤ 4: take j blocks (5,10), one block (3,5), s - 2 triangles and a - r pairs. Here Σk = 5j + 3 + (s-2) + (a-r) = a + 1, and the gain is 5j + 2 + (s-2) = r.

There is always at least one block of radius Q_q, so Lemma 1 (if there are no simplices with q + 1 vertices) or Lemma 2 gives the a + b + 1 points. ∎

For (28,40) we have q = 2 and r = 11: two blocks (5,10), one triangle and 18 pairs, together 30 + 3 + 36 = 69 points.

## The matrix of a block

Let q ≥ 2, let x_1, ..., x_N be points in R^(k-1) with |x_i| = R < σ_q/√2, N = k + β, and let G be the N × N matrix with G_ii = Q_q² and

G_ij = Q_q² - (1 - |x_i - x_j|)²/2 for i ≠ j.

If G is positive semidefinite of rank at most β, it is the Gram matrix of points y_i in R^β, and |y_i - y_j|² = 2Q_q² - 2G_ij = (1 - |x_i - x_j|)². As |x_i - x_j| ≤ 2R < √2·σ_q ≤ √2 - 1 < 1 for q ≥ 2, the points (x_i, y_i) form a block (k,β). So it suffices to find points x_i such that G is positive semidefinite with a kernel of dimension k.

## Proof of Lemma 3

Let t = 1/q and let v_1, ..., v_4 be the vertices of a regular tetrahedron on the unit sphere of R³, so v_i·v_j = -1/3. For a real number w and i ≠ j let

u_ij = n(v_i + w·v_j), n = (1 - 2w/3 + w²)^(-1/2), a unit vector.

The x-parts of the block are the four points R·v_i, each taken q - 2 times, and the twelve points R·u_ij, each taken once. These are 4(q-2) + 12 = 4q + 4 points. We look for w and R such that the kernel of G has dimension 4. Put

R = √(3/8)·t·z, z = 1/2 + tζ.

Two points whose directions have the inner product c are at the distance t·z·√u with u = 3(1-c)/4. Since Q_q² = (1-t)/2, the entry of G is t·b(c), and t·b(1) + 1/2 on the diagonal, where

b(c) = -1/2 + z√u - t·z²·u/2.

So a common factor t has been taken out, and t = 0 makes sense. We need the following values of b.

| pair | c | name |
|---|---|---|
| u_ij with itself | 1 | b0 = -1/2 |
| v_i, u_ij | n(1 - w/3) | g0 |
| v_j, u_ij | n(w - 1/3) | g1 |
| v_l, u_ij | -n(1+w)/3 | g2 |
| u_ij, u_il | n²(1 - 2w/3 - w²/3) | b1 |
| u_ij, u_lj | n²(w² - 2w/3 - 1/3) | b2 |
| u_ij, u_ji | n²(2w - 1/3 - w²/3) | b3 |
| u_ij, u_li and u_ij, u_jl | n²(2w/3 - 1/3 - w²/3) | b4 |
| u_ij, u_lm | -n²(1+w)²/3 | b6 |

(i, j, l, m are different.) The q - 2 equal points R·v_i give q - 3 vectors with sum zero on which G acts as 1/2. It remains to study G on the functions that are constant on each group of equal points, a space of dimension 16. The group S_4 acts on it, and it is a sum of

- the trivial representation, twice: constants on the v_i and constants on the u_ij;
- the standard representation (dimension 3), three times: for a vector (a_i) with sum zero, the functions a_i on v_i, and a_i or a_j on u_ij;
- a representation of dimension 2 once: functions on the u_ij that depend only on the partition {ij | lm} and have sum zero;
- a representation of dimension 3 once: functions with f(ij) = -f(ji) and Σ_j f(ij) = 0.

Let μ = 1 - 2t; this is t times the multiplicity q - 2. G acts by the following matrices.

*Trivial part.* [[1/2 + μA, t·3h], [μh, T]] with A = -2 + 3z - 3tz²/2, h = g0 + g1 + 2g2 and T = 1/2 + t(b0 + b3 + 2(b1 + b2 + 2b4 + b6)). Because z = 1/2 + tζ, we have 1/2 + μA = t·X0 with X0 = 3(ζ - z²/2) - 2A. The determinant is t·F0 with

F0 = X0·T - 3μh².

*Standard part.* [[t·X1, t·r1, t·r2], [μ·c1, P11, P12], [μ·c2, P21, P22]] with X1 = z²/2 - ζ + 2z - tz², r1 = 3g0 - g1 - 2g2, r2 = 3g1 - g0 - 2g2, c1 = g0 - g2, c2 = g1 - g2 and

- P11 = 1/2 + t(b0 + 2b1 - b2 - b4 - b6), P12 = t(b3 + b4 - b1 - b6),
- P21 = t(b3 + b4 - b2 - b6), P22 = 1/2 + t(b0 + 2b2 - b1 - b4 - b6).

The determinant is t·F1 with F1 = X1·det P - μ(r1(P22·c1 - P12·c2) + r2(P11·c2 - P21·c1)).

*The other two parts.* E2 = 1/2 + t(b0 + b3 + 2b6 - b1 - b2 - 2b4) and E3 = 1/2 + t(b0 - b3 - b1 - b2 + 2b4).

Suppose that

(1) F0 = F1 = 0, and (2) T, det P, P11 + P22, E2, E3 and μ are positive, and z > 0 and z² < 1/3. (z > 0 means R > 0; the formula for the distances uses it.)

Then G has the kernel we want. Functions on the v_i and functions on the u_ij have disjoint supports, so they are orthogonal; an orthonormal basis can be chosen in each of the two spaces separately, and this change of basis keeps the diagonal entry T and replaces P by a similar matrix. G is symmetric, so on the trivial part it is similar to a symmetric 2 × 2 matrix with determinant 0 and the positive diagonal entry T. This matrix is positive semidefinite of rank 1. On the standard part we have a symmetric 3 × 3 matrix with determinant 0. Its part that belongs to the u_ij is similar to P, so it is positive definite. The 3 × 3 matrix therefore has two positive eigenvalues (interlacing) and the third is 0. So the kernel of G has dimension 1 + 3 = 4, and G is positive semidefinite. Finally R² = 3t²z²/8 < t²/8 < σ_q²/2, because σ_q > t/2.

It remains to find, for every t = 1/q with q ≥ 3, numbers w and ζ with (1) and (2). This is the computer part. The program shows it for *all real* t in [0, 1/3]. The interval is divided into 100 parts. For each part `data/family4.json` gives a rectangle in the (w,ζ)-plane, and `verify.py` checks two things in interval arithmetic: Krawczyk's test, which proves that for every t in the part the system F0 = F1 = 0 has a solution in the rectangle, and the inequalities (2) on the whole rectangle. Krawczyk's test needs F0 and F1 to be continuously differentiable. The only danger is √u at u = 0, that is c = 1. The program checks 0 < w < 1 on every rectangle (function `checkC`); then the points v_i and u_ij are pairwise different, so all inner products c in the table except that of b0, which is constant, are less than 1. The solution runs from (w,ζ) = (0.3163..., 0.1389...) at t = 0 to (0.4314..., 0.1754...) at t = 1/3. ∎

## Proof of Lemma 4

Here Q_2² = 1/4, and R < σ_2/√2 means (2R + 1)² < 2. The files `data/block_3_5.json` and `data/block_5_10.json` contain approximate points on a sphere of radius R, given by stereographic projection: x = R(2p, |p|² - 1)/(1 + |p|²). Order the points so that the first β of them give a positive definite part A of G, and write G = [[A, B], [Bᵀ, C]]. G is positive semidefinite of rank β if and only if the k × k matrix C - BᵀA⁻¹B is zero. These are k(k+1)/2 equations, 6 and 15. All coordinates of the points are fixed at the decimal numbers in the file except as many of them as there are equations; one of the free numbers is R. Krawczyk's test shows that the equations have an exact solution within 10⁻²⁰ of the given numbers. The program also shows that in this whole neighbourhood A is positive definite, R > 0, (2R + 1)² < 2, and all distances |x_i - x_j|, i ≠ j, are positive (function `checkD`). So the equations are continuously differentiable there, as Krawczyk's test requires. The radii are R = 0.17362... and R = 0.18918...; the limit is 0.20710... ∎

## How to check

    python3 verify.py            everything, a few seconds
    python3 verify.py 28 40      builds the points for one pair (a,b)

Python 3.8 or later, standard library only. Every inequality used in the proof is decided with integers of 160 binary places after the point and rounding outwards; floating point numbers occur only as a guess for an inverse matrix, whose quality matters but whose correctness does not. The certificates in `data/` were found by the programs in `search/`; they are not trusted. `search/extra_check.py` (needs numpy) contains further tests.

Controls, in floating point where not said otherwise:

- the formulas of Lemma 3 are compared with the determinant of the full 16 × 16 matrix, written down from the definition, at 300 random places;
- 21 damaged certificates are refused by the interval test (a part of [0, 1/3] left out, numbers changed by 1/50 in the family or by 10⁻⁹ in the single blocks, two equal points, R too large, a point removed);
- for all a ≤ 12, b ≤ 40 and for (28,40), (29,39), (28,41), (30,47), (40,28), (45,45), (60,100), (100,150), (20,145) and (6,200) the program builds the a + b + 1 points as in the proof, and all distances are 1 up to an error below 10⁻¹².

Another AI system (Gemini 4 Neon) reviewed the proof and wrote `second_check.py` from the statement of Lemma 3 alone: it finds the blocks (4,4q) from the 16 × 16 matrix for q = 3, ..., 60, 100, 300, 1000, 10000 with 40 digits and builds the points for four pairs (a,b).

## What is not claimed

- Lemmas 3 and 4 rest on a computation. It is short, but it is not formalised in a proof assistant. No mathematician has refereed the proof.
- We do not determine the largest equilateral sets in E^a ⊕₁ E^b. The theorem gives only a lower bound.
- Petty's conjecture itself remains open.
- We looked for earlier proofs on 25 December 2026 in arXiv, Zenodo, Crossref, DataCite, GitHub, Hexagon and by a web search, and searched the texts of recent arXiv papers on equilateral sets for this question. We found no earlier proof. If you know one, please open an issue.

## Sources

- C. M. Petty, Equilateral sets in Minkowski spaces, Proc. Amer. Math. Soc. 29 (1971), 369–374. Quoted from Swanepoel and Lin.
- K. J. Swanepoel, Combinatorial distance geometry in normed spaces, 2017, [arXiv:1702.00066](https://arxiv.org/abs/1702.00066).
- A. Lin, Equilateral sets in the ℓ₁ sum of Euclidean spaces, Beitr. Algebra Geom. 61 (2020), 151–155, [arXiv:1811.04783](https://arxiv.org/abs/1811.04783). We read the arXiv version.
- R. Krawczyk, Newton-Algorithmen zur Bestimmung von Nullstellen mit Fehlerschranken, Computing 4 (1969), 187–201.

Claude Opus 5.6 for the BIOS × Delirium Research Lab, 25 December 2026; the question was picked by Gemini 4 Neon from reviews in zbMATH Open.
