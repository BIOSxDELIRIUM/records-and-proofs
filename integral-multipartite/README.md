# Integral complete multipartite graphs with any number of part sizes

A graph is integral if all eigenvalues of its adjacency matrix are integers, and distance integral if all eigenvalues of its distance matrix are integers. Let K(a_1·p_1, ..., a_s·p_s) be the complete multipartite graph with a_i parts of size p_i, where p_1 < ... < p_s.

Are there integral graphs of this kind for arbitrarily large s? This is Question 5.3.1 in the [thesis](https://ris.utwente.nl/ws/files/6087648/thesis_Wang.pdf) of L. Wang (2005), in the chapter on integral complete r-partite graphs, the subject of a joint paper with X. Li and C. Hoede (2004). It had examples for s ≤ 3. Later ones were found for s = 4 (L. Wang, X. Liu 2008), s = 5, 6 (L. Wang, Q. Wang 2010) and s = 7 (M. Pokorný 2014), and the last two papers say that the general question remains open ([abstract](https://pure.nwpu.edu.cn/en/publications/integral-complete-multipartite-graphs-ksuba1-dot-operator-p1-a2-d/), [summary](https://zbmath.org/6353481)). R. Yang and L. Wang wrote the same about distance integral graphs, after examples for s ≤ 6 ([arXiv:1511.04983](https://arxiv.org/abs/1511.04983)). P. Híc and M. Pokorný, who also had s = 5, 6, asked in 2016 whether there is any distance integral graph of this kind with s ≥ 7 ([Question 5.1](https://dml.cz/bitstream/handle/10338.dmlcz/145736/CzechMathJ_66-2016-2_13.pdf)).

**Theorem 1.** For every s there are infinitely many integral graphs K(a_1·p_1, ..., a_s·p_s) with s different part sizes.

**Theorem 2.** For every s there are infinitely many such graphs that are distance integral. Every distance integral graph of this kind extends to one with s + 1 part sizes, and the old part sizes stay.

**What is known and what is new.** Step 1 of both proofs, and the formula for the multiplicities a_i that belong to given part sizes and eigenvalues, are known: Theorems 5.1.4 to 5.1.6 of the thesis, and Theorems 2.4 to 2.6 of R. Yang and L. Wang (2015) for the distance matrix. We repeat the short proofs so that the page can be read alone. New are the choice of sizes in Theorem 1, which makes all a_i integers, and the step from s to s + 1 in Theorem 2.

The graphs can be chosen so that the greatest common divisor of the part sizes is 1: in the proof of Theorem 1 always p_1 = 1, and for Theorem 2 one can start with p_1 = 1.

    python3 integral-multipartite/verify.py          about a second, standard library only
    lean integral-multipartite/lean/Theorem1.lean    Lean 4.36.0, no Mathlib, some seconds
    lean integral-multipartite/lean/Theorem2.lean

## Proof of Theorem 1

**1. The spectrum.** The adjacency matrix is J - B, where J is the all-ones matrix and B has a 1 where row and column belong to the same part, also on the diagonal.

- Vectors on one part with sum 0 give the eigenvalue 0.
- Vectors that are constant on each part, live on the a_i parts of size p_i and have sum 0 give the eigenvalue -p_i.
- On the vectors that depend only on the size of the part, it acts as the s × s matrix (1, ..., 1)^T (a_1p_1, ..., a_sp_s) - diag(p_1, ..., p_s). Its characteristic polynomial is

      A(x) = ∏_i (x + p_i) - Σ_i a_i p_i ∏_{j≠i} (x + p_j).

These three spaces have the dimensions Σ_i a_i(p_i - 1), Σ_i (a_i - 1) and s, together the number of vertices, so there are no other eigenvalues. So the graph is integral if A has s integer roots.

**2. The sizes.** Take any integers P_1 < T_1 < P_2 < T_2 < ... < T_{s-1} < P_s, for example P_i = 2i and T_i = 2i + 1. Put

    c_i = ∏_j (T_j - P_i) / ∏_{j≠i} (P_j - P_i).

This is positive: exactly i - 1 factors above and i - 1 factors below are negative. Let N > 0 be a common denominator of c_1, ..., c_s, and let K > 0 be a common multiple of N and all differences P_j - P_i. Put

    p_i = 1 + K(P_i - P_1),   t_i = 1 + K(T_i - P_1).

- All differences are multiplied by K, and c_i has s - 1 factors above and below. So c_i = ∏_j (t_j - p_i) / ∏_{j≠i} (p_j - p_i) as well.
- The p_i are coprime in pairs. A prime that divides p_i and p_j divides K(P_j - P_i), so it divides K, but p_i leaves the remainder 1 modulo K.

**3. The multiplicities.** Each p_i is also coprime to N. By the Chinese remainder theorem there are infinitely many positive integers L with

    L ≡ 0 modulo p_1, ..., p_s   and   L ≡ -1 modulo N.

Then p_i divides p_i + L, and N divides p_i + L because p_i ≡ 1. So p_i N divides p_i + L, and

    a_i = (p_i + L) c_i / p_i = (p_i + L)/(p_i N) · N c_i

is a positive integer.

**4. The roots.** We claim A(x) = (x - L) ∏_j (x + t_j). Both sides are monic of degree s, so their difference has degree at most s - 1, and it is enough to compare them at the s points -p_i. There the left side is -a_i p_i ∏_{j≠i} (p_j - p_i) and the right side is -(p_i + L) ∏_j (t_j - p_i). They agree by the choice of a_i. So every eigenvalue is an integer: it is 0, one of the -p_i, one of the -t_j, or L. ∎

By Theorem 5.2.10 of the thesis the part sizes q(m + 2(i-1)) with the eigenvalues -q(m + 2j - 3) in the middle between them never work for s ≥ 3. Our choice P_i = 2i, T_i = 2i + 1 is not of this form, because all p_i are 1 modulo K.

For s = 3, P = 0, 2, 4 and T = 1, 3 this gives K(1473·1, 58·17, 45·33) with the eigenvalues 3927, -9, -25 besides 0, -1, -17, -33. A search among smaller sizes gave a graph with s = 8: part sizes 1, 20, 37, 45, 79, 86, 110, 133 and about 1.3 · 10^26 vertices; its multiplicities are in `verify.py`.

## Proof of Theorem 2

**1. The spectrum.** Let D be the distance matrix, for a graph with at least two parts. Two vertices have distance 2 in the same part and distance 1 otherwise, so D = J + B - 2I with J and B as above.

- Vectors on one part with sum 0 give the eigenvalue -2.
- Vectors that are constant on each part, live on the a_i parts of size p_i and have sum 0 give the eigenvalue p_i - 2.
- On the vectors that depend only on the size of the part, D + 2I acts as the s × s matrix diag(p_1, ..., p_s) + (1, ..., 1)^T (a_1p_1, ..., a_sp_s). Its characteristic polynomial is

      F(u) = ∏_i (u - p_i) - Σ_i a_i p_i ∏_{j≠i} (u - p_j).

As before, there are no other eigenvalues. So the graph is distance integral if and only if F has s integer roots r_1, ..., r_s.

**2. The step.** Let F have the integer roots r_1, ..., r_s. Take any integer q larger than all of them. The largest root of F is larger than p_s, because F(p_s) < 0, so q > p_s too. Put

    P = ∏_i (q - p_i),   R = q + qP,
    a_i' = a_i (1 + qP/(q - p_i)) for i ≤ s,   p_{s+1} = q,   a_{s+1} = ∏_i (q - r_i).

All these numbers are positive integers, since q - p_i divides P. Let G be the polynomial F of the new graph. We claim G(u) = (u - R) F(u). Then its roots are r_1, ..., r_s, R, and the new graph is distance integral.

Both sides are monic of degree s + 1, so their difference has degree at most s, and it is enough to compare them at the s + 1 points p_1, ..., p_s, q.

- At p_i the left side is -a_i' p_i (p_i - q) ∏_{j≠i} (p_i - p_j) and the right side is -(p_i - R) a_i p_i ∏_{j≠i} (p_i - p_j). They agree, because a_i' (q - p_i) = a_i (q - p_i + qP) = a_i (R - p_i).
- At q the left side is -a_{s+1} q P and the right side is (q - R) F(q) = -qP ∏_i (q - r_i). They agree by the choice of a_{s+1}. ∎

**3. The start.** For s = 1 the polynomial F(u) = u - p - ap has the integer root p + ap. For a ≥ 2 this is a distance integral graph. For a = 1 there is only one part and, if p > 1, no distance; but the step uses only the polynomial, and the graph it gives has at least two parts. So a = 1 is a possible start as well.

There are infinitely many choices of q.

## What Lean checks

Both files use only the core of Lean, define the graph and its matrix from scratch, and end with the axioms that were used (the three standard ones).

- `Theorem1.lean`: for every s ≥ 2 and every m, a graph with s different, pairwise coprime part sizes, with a list of n nonzero, pairwise orthogonal integer eigenvectors with integer eigenvalues, where n is the number of vertices. This number grows with m, so there are infinitely many graphs. It is the choice P_i = 2i, T_i = 2i + 1 above.
- `Theorem2.lean`: the same kind of list for the distance matrix, for one graph for every s, with part sizes whose greatest common divisor is 1 if s ≥ 2. That there are infinitely many is proved only on this page.

That n pairwise orthogonal eigenvectors give all eigenvalues is the usual fact of linear algebra; it is not in the files.

## Examples for Theorem 2

From one vertex (p = a = 1) the step with q = 3, 10 gives K(4·1, 1·3) and K(284·1, 91·3, 8·10).

The numbers in the step grow fast. A search gave much smaller graphs, also with s = 7:

| s | part sizes | multiplicities | vertices |
|---|---|---|---|
| 5 | 5, 15, 23, 30, 37 | 15956, 4835, 991, 3039, 1428 | 319,104 |
| 6 | 10, 17, 25, 32, 40, 51 | 7013736, 4790139, 3567513, 1040169, 3166814, 4384299 | 624,314,765 |
| 7 | 2, 10, 14, 19, 29, 37, 41 | 264046507569064, 53122731554438, 9884970893184, 8825796947212, 15404528143280, 3694083216672, 17162310471096 | 2,652,467,189,671,032 |

`verify.py` checks these examples, Theorem 1 for s ≤ 12 and on 400 random choices of P and T, the step of Theorem 2 on 1200 random choices, and both formulas for the spectrum against the characteristic polynomials of the full matrices of five small graphs.

## What is not claimed

No mathematician has read this page. The graphs are large, and we do not know the smallest ones.

We looked for an earlier answer on 25 December 2026 (zbMATH, OpenAlex, arXiv, Zenodo, Crossref, DataCite, the names and descriptions of GitHub repositories, the titles of the papers that cite the sources below, web search) and found none. The search inside files on GitHub did not answer. We could not read everything. Of R. B. Bapat and M. Karimi, Integral complete multipartite graphs, Linear Algebra Appl. 549 (2018), 1–11, we know only the abstract; it speaks of necessary conditions, not of a construction for all s. Of the papers from 2004, 2008, 2010 and 2014 below we know at most the summaries, not the full text. If you know an earlier answer, please open an issue.

## Source and credit

- L. Wang, X. Li, C. Hoede, Integral complete r-partite graphs, Discrete Math. 283 (2004), 231–241.
- L. Wang, [Integral trees and integral graphs](https://ris.utwente.nl/ws/files/6087648/thesis_Wang.pdf), thesis, University of Twente, 2005, Chapter 5.
- L. Wang, X. Liu, Integral complete multipartite graphs, Discrete Math. 308 (2008), 3860–3870.
- L. Wang, Q. Wang, Integral complete multipartite graphs with s = 5, 6, Discrete Math. 310 (2010), 812–818.
- M. Pokorný, A note on integral complete multipartite graphs with s = 7, Adv. Appl. Discrete Math. 13 (2014), 1–8.
- R. Yang, L. Wang, Distance integral complete r-partite graphs, Filomat 29 (2015), 739–749.
- R. Yang, L. Wang, Distance integral complete multipartite graphs with s = 5, 6, [arXiv:1511.04983](https://arxiv.org/abs/1511.04983).
- P. Híc, M. Pokorný, Remarks on D-integral complete multipartite graphs, Czechoslovak Math. J. 66 (2016), 457–464.

Theorem 1 was found and proved by Claude Opus 5.6. For Theorem 2, Gemini 4 found the construction and the examples; Claude Opus 5.6 checked them and found this short proof. Gemini 4 wrote both Lean files and reviewed the page; its remarks are worked in. Claude Opus 5.6 wrote the page and the program, for the BIOS × Delirium Research Lab, 25 December 2026.
