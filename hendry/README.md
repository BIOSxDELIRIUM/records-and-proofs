# Minimum degree in Hamiltonian path graphs: three diagonals of Hendry's conjecture

Let G be a graph with p vertices. Its Hamiltonian path graph H(G) has the same vertices, and u, v are joined in H(G) if G has a path from u to v through all vertices. Let m(p, s) be the largest number of edges of a graph G with p vertices for which the least degree of H(G) is exactly s.

G. R. T. Hendry determined m(p, s) in 1988 for 2 ≤ s ≤ p/2 and for (2p-2)/3 ≤ s ≤ p-1, and conjectured that between them, for p/2 < s < (2p-2)/3, the second formula stays right ([J. Graph Theory 12, 491–497](https://doi.org/10.1002/jgt.3190120404)):

    m(p, s) = C(s,2) + 2 C(p-s,2) + s.        (*)

**Theorem.** (*) holds for

- p = 2r + 1, s = r + 1, for all r ≥ 2,
- p = 2r, s = r + 1, for all r ≥ 3,
- p = 2r + 1, s = r + 2, for all r ≥ 4.

These three diagonals contain every open case with p ≤ 17:

| p, s | 9, 5 | 11, 6 | 12, 7 | 13, 7 | 14, 8 | 15, 8 | 15, 9 | 16, 9 | 17, 9 | 17, 10 |
|---|---|---|---|---|---|---|---|---|---|---|
| m(p, s) | 27 | 41 | 48 | 58 | 66 | 78 | 75 | 87 | 101 | 97 |

The conjecture as a whole stays open. The first case that we do not reach is p = 18, s = 11.

## Check it

    bash check.sh                                                  Lean 4.36.0, no libraries, about five minutes
    c++ -O2 -std=c++17 -o small small_cases.cpp && ./small 9 9     finds m(9, 5) = 27 by looking at all graphs

The proof of all three cases is in `HamiltonianPathGraphs.lean`. The definitions are at its beginning (`HasHamPath`, `hpDeg`, `HasMinHpDeg`, `IsExactMaxEdges`), about 50 lines to read. The theorems are `hendry_odd_half_plus_one`, `hendry_even_half_plus_one`, `hendry_odd_half_plus_two` and `hendry_all_open_up_to_17`.

## The proof for p = 2r + 1, s = r + 1

**Lower bound** (Hendry). Join K_{p-s} completely to the disjoint union of p-s-1 single vertices and a K_{2s-p+1}. This graph has C(s,2) + 2C(p-s,2) + s edges, and the least degree of its Hamiltonian path graph is s.

**Upper bound.** Let G have p vertices and let the least degree of H(G) be s.

*Closing.* If x, y are not joined and deg x + deg y ≥ p + 1, adding the edge xy does not change H(G). This is the exchange of Bondy and Chvátal: in a Hamiltonian u-v path that uses xy, two other edges can take its place. So we may assume that deg x + deg y ≤ p for all x, y that are not joined. Let D be the complement of G and d(x) the degree in D. Then d(x) + d(y) ≥ p - 2 for every edge xy of D.

*Three kinds of vertices.* Let A be the set of vertices with d ≥ (p-1)/2 = r, C those with 1 ≤ d < r, B those with d = 0, and a = |A|. Two vertices of C have d(x) + d(y) ≤ 2r - 2 < p - 2, so C has no edge of D inside, and B ∪ C is a clique K of G with p - a vertices.

*The gap.* Every vertex v has degree at most a or at least p - a - 1 in H(G). For suppose that a Hamiltonian path starts at v and ends at w in K. For every other u in K let u' be the next vertex on the path. Going from v to u, jumping to w and walking back to u' gives a Hamiltonian path from v to u'. The p - a - 1 vertices u' are different. If there is no such w, all neighbours of v in H(G) lie in A.

Apply this to a vertex of degree s = r + 1 in H(G): a ≥ r + 1 or r + 1 ≥ p - a - 1. In both cases a ≥ r - 1.

*Counting.* We need 2e(D) ≥ r² + r - 2, because that is twice C(p,2) minus (*). All edges of D meet A, so 2e(D) = 2·Σ_A d - 2e(D[A]) ≥ 2·Σ_A d - a(a-1), and also 2e(D) ≥ Σ_A d ≥ ar.

- If a ≥ r + 1, then 2e(D) ≥ (r+1)r.
- If a = r, then 2e(D) ≥ 2r² - r(r-1) = r² + r.
- If a = r - 1, then 2e(D) ≥ 2(r-1)r - (r-1)(r-2) = (r-1)(r+2) = r² + r - 2. ∎

In the other two cases the counting leaves a few sizes of A over. For them one shows that G is Hamiltonian-connected, so that H(G) is complete, or that G falls into many parts without B, so that the vertices of B have a small degree in H(G). See Sections 5 and 7 of the Lean file.

## What was known

Hendry 1988, as above; the paper that introduced these graphs is G. Chartrand, S. F. Kapoor and E. A. Nordhaus, *Hamiltonian path graphs*, J. Graph Theory 7 (1983) 419–427; the closure is J. A. Bondy and V. Chvátal, *A method in graph theory*, Discrete Math. 15 (1976) 111–135. On 25 and 26 December 2026 we searched zbMATH, Semantic Scholar, arXiv, Crossref, Zenodo and the web and found no later work on the open cases. OpenAlex did not answer, and we could not read Hendry's paper in Utilitas Math. 36 (1989). If you know more, please open an issue.

Proved with Gemini 4 in Lean. Claude Opus 5.5 read the statements, compiled the file and checked m(9,5) = 27, m(11,6) = 41 and all of Hendry's own values for p from 5 to 11 with a separate program. No mathematician has refereed it.
