# For which n is there a 13-regular nut graph with n vertices?

A nut graph is a simple graph whose adjacency matrix has a kernel of dimension 1, spanned by a vector without zeros. P. W. Fowler and others found all orders n of d-regular nut graphs for d from 3 to 11 in 2020 ([Discuss. Math. Graph Theory 40, 533–557](https://zbmath.org/1433.05153)), N. Bašić, M. Knor and R. Škrekovski for d = 12 in 2022: all n ≥ 16 ([Art Discrete Appl. Math. 5, P2.01](https://zbmath.org/7612273)). The next case is d = 13.

**Theorem.** A 13-regular nut graph with n vertices exists if and only if n is even and n ≥ 18.

    python3 verify.py      the 13 starting graphs in exact fractions, a few seconds, standard library

## Proof

**No others.** The sum of the degrees 13n is even, so n is even, and n ≥ 14. For n = 14 the graph is complete and its matrix J - I is invertible. Let n = 16. The complement is 2-regular, that is a union of cycles; let C be its matrix, so that A = J - I - C. If Ax = 0, then the entries of x have sum 0, because x is orthogonal to the all-ones vector, which belongs to the eigenvalue 13. So x + Cx = 0: on each cycle of the complement any three consecutive entries have sum 0. Conversely each such x has sum 0 and lies in the kernel. On a cycle of length m these vectors form a space of dimension 2 if 3 divides m and 0 if not. So the kernel has even dimension, never 1.

**From n to n + 26** (the construction of Fowler). Let G be a 13-regular nut graph, v a vertex with the neighbours u_1, ..., u_13. Remove the edges at v, add vertices p_i and q_i, and join p_i to u_i, q_i to v, and p_i to q_j for all i ≠ j. All degrees are 13. Let y be in the kernel of the new graph, P the sum of the y(p_i) and Q that of the y(q_i).

- At v: Q = 0. At p_i: y(u_i) + Q - y(q_i) = 0, so y(q_i) = y(u_i), and the y(u_i) have sum Q = 0.
- At q_i: y(v) + P - y(p_i) = 0, so all y(p_i) are the same number t, and y(v) = -12t.
- At the old vertices: the old equations hold if v is given the value t.

So y comes from a vector in the kernel of G, and every such vector gives one back. The new kernel has dimension 1 too, and its vector has no zero.

**The start.** `graphs.json` has a 13-regular nut graph for each of n = 18, 20, ..., 42. These are 13 numbers in a row, so with steps of 26 they give every even n ≥ 18. ∎

The same holds over every field of characteristic 0, as the rank of an integer matrix does not depend on it.

## What was known

That there are 13-regular nut graphs for infinitely many n is known: N. Bašić, I. Damnjanović and P. W. Fowler, *On the degrees of regular nut graphs and Cayley nut graphs* ([arXiv:2410.14063](https://arxiv.org/abs/2410.14063)). On 25 and 26 December 2026 we searched zbMATH, arXiv, Crossref, DataCite, Zenodo, GitHub and the web for the exact list and did not find it. If you know it, please open an issue.

The graphs and a complete proof in Lean were found with Gemini 4. GPT-6.3-astra was asked to refute the result; it compiled the Lean file, checked the graphs with a program of its own, and found the argument for n = 16. The program here was written by Claude Opus 5.6. No mathematician has refereed it.
