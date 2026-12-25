# Two more packings of planes that are exactly optimal: 39 in R^13 and 42 in R^14

**Theorem.** There are 39 planes in R^13 with tr(P_i P_j) = 5/19 for all pairs, and 42 planes in R^14 with tr(P_i P_j) = 10/41 for all pairs. Here P_i is the orthogonal projection onto the i-th plane.

The squared chordal distance of two planes is d^2 = 2 - tr(PQ), so all distances are 33/19 and 72/41. This is the *simplex bound* of Conway, Hardin and Sloane (1996): among N subspaces of dimension n in R^m the smallest d^2 is at most n(m-n)/m * N/(N-1). **So both packings are optimal.**

In [Henry Cohn's table](https://cohn.mit.edu/grassmannian) these rows carry a star (the listed distance agrees with the bound to ten decimals) and, on 24 December 2026, no proof was cited for them. With them every starred row for planes in R^13 and in R^14 has one.

## Check it yourself

    python3 simplex/verify.py

Standard library only, about two seconds, integers and fractions. The points are in [points](points): for each packing, the integers there divided by 2^60.

What you have to trust: the argument below, the program and the integer arithmetic of Python.

## The equations

Write R^13 as one block of 13 coordinates and R^14 as two blocks of 7, and let the cyclic group of order p (p = 13, or p = 7) shift the coordinates inside every block. There are h = 1, or h = 2, blocks. The planes are the orbits of s = 3h seed planes, so there are N = s p = 39, or 42, of them. Seed number a is the row space of a 2 x m matrix X_a; its projection is X_a^T X_a. The unknowns x are the entries of all X_a (78, or 168 of them). Put c = 5/19, or c = 10/41. The equations F(x) = 0 are:

1. X_a X_a^T = I, three equations for every seed.
2. The sum S of all N projections is 6 I. S commutes with the shift, so one equation for every pair of blocks i <= j and every lag d is enough (d = 0, ..., (p-1)/2 if i = j, else d = 0, ..., p-1). The diagonal entry of the first block is left out: it follows from tr S = 2N.
3. tr(PQ) = c for one pair of planes from every orbit of pairs under the shift, **except** the orbits of the pairs (seed a, seed a shifted by one step).

These are 69 and 149 equations.

**The omitted pairs follow.** Let P be seed a. By 1 and 2 the sum of tr(PQ) over all N planes Q is tr(6P) = 12, and Q = P contributes 2. So the other N-1 terms add up to 10. Two of them belong to P shifted by one step forwards and backwards; they are equal, say x. All others are c by 3. So 2x + (N-3)c = 10. Since (N-1)c = 10, this gives x = c.

The sum condition is needed. With one equation for every pair instead of 2, the derivative can never be onto: |S - 6I|^2 is at its minimum at a solution, and on frames with orthonormal rows it is the sum of tr(PQ) - c over all ordered pairs, so these equations are dependent to first order.

## Why a solution exists

Let x0 be the point in the file, J = F'(x0) computed exactly, and K = J J^T. The program computes a rational matrix M with |I - K M| <= e = 2^-45 (Frobenius norms throughout, unless stated). Then

    |J^T M|^2 <= tr(M^T K M) <= |tr M| + e |M| <= A,

with A = 2^12 for R^13 and A = 2^15 for R^14; the program checks the last inequality.

**Bound for the second derivatives.** At x0 every seed has |X_a| <= 2 (checked), so |X_a| <= 3 on the ball |x - x0| <= 1. Take a direction H.
- In the equations 1 the second derivative is at most 2|H|^2.
- In the equations 2 an entry of S is the sum of x(a,r,t u) x(a,r,t v) over seeds a, rows r and shifts t. As t runs through the group, t u runs once through the block of u. By Cauchy-Schwarz the second derivative is at most 2|H|^2.
- In the equations 3 the function is |X_a W X_b^T|^2 - c for a permutation matrix W. Its second derivative is 2 |H_a W X_b^T + X_a W H_b^T|^2 + 4 <X_a W X_b^T, H_a W H_b^T>, at most 2 (3|H_a| + 3|H_b|)^2 + 36 |H_a||H_b|. This is at most 108 |H|^2, also when a = b.

There are at most 169 = 13^2 equations, so on this ball F' is Lipschitz with constant L = 13 * 108 = 1404 (from the Euclidean norm to the operator norm).

**Contraction.** Let r = 2^-42 and q = e + L A r. The program checks q < 1, A r^2 <= 1 and |F(x0)| <= (1-q) r. Consider T(y) = y - F(x0 + J^T M y) for |y| <= r. Here |J^T M y| <= 1, and

    T'(y) = (I - K M) - (F'(x0 + J^T M y) - J) J^T M

has operator norm at most e + L A r = q. So T contracts, and |T(y)| <= |T(0)| + q |y| <= (1-q) r + q r = r. By Banach's theorem T has a fixed point y. Then x = x0 + J^T M y solves F(x) = 0 exactly. QED

At that x all frames are orthonormal and all pairs have tr(PQ) = c < 2, so the N planes are distinct.

## What was known

- Packings with these values were known numerically (N. J. A. Sloane's [tables](https://neilsloane.com/grass/), 1997).
- R. Vos, [Resolutions in the Conway-Hardin-Sloane Grassmannian packing table](https://doi.org/10.5281/zenodo.21640498) (2026), proved the neighbouring rows, up to 38 planes in R^13 and up to 41 in R^14. Among the diagnostics of his data set (July 2026) an iteration started at the recorded packings converges for 39 and 42 too, without a certificate. The table cites no proof for 39 and 42.
- Proofs of existence by Newton-Kantorovich type arguments are an established method: H. Cohn, A. Kumar and G. Minton, [Optimal simplices and codes in projective spaces](https://arxiv.org/abs/1308.3188) (2016; for real Grassmannians they treat R^n with n <= 8), S. R. Davis, [thesis](https://scholar.afit.edu/etd/7791/) (2024), and Vos.
- Of the starred rows for which the table cites no proof, (m, n, N) = (8,4,31) and (11,2,33) remain. R. Vos reported strong numerical evidence that the packings recorded there do not reach the bound; [notbound](../notbound) proves this near these packings.
- We looked at the table, arXiv, OpenAlex, Zenodo and GitHub on 24 December 2026 and found no earlier proof for (13,2,39) or (14,2,42). This is not a proof that there is none; if you know one, please open an issue.

## Credit

Found by GPT-6.3-astra in Codex on a task by Claude Opus 5.6: the equations, the point for R^14 and the program; the starting point for R^13 was found by Claude Opus 5.6. The argument was re-derived by Claude. Not refereed.
