# Four edge Folkman numbers

Write G → (a,b) if every colouring of the edges of G in red and blue contains a red K_a or a blue K_b. The edge Folkman number F_e(a,b;q) is the least number of vertices of a graph G without K_q such that G → (a,b). A sum of graphs is their join: all edges between different parts are present. C_5 is the pentagon.

**Theorem 1.** K_8 + C_5 + C_5 → (3,5), K_12 + C_5 + C_5 → (4,4), K_5 + C_5 + C_5 + C_5 → (3,5) and K_9 + C_5 + C_5 + C_5 → (4,4).

**Theorem 2.**

| number | value | known before | the graph |
|---|---|---|---|
| F_e(3,5;13) | **18** | 18 (C. A. Wood 2013, SAT solver); before him 18 to 21 (Lin 1972; Kolev 2008) | K_8 + C_5 + C_5 |
| F_e(4,4;17) | **22** | 22 to 25 (Lin 1972; Kolev 2011, Theorem 2) | K_12 + C_5 + C_5 |
| F_e(3,5;12) | **20** | at least 20 (Nenov 1981) | K_5 + C_5 + C_5 + C_5 |
| F_e(4,4;16) | **24** | at least 24 (Nenov 1981) | K_9 + C_5 + C_5 + C_5 |

In the first three rows the graph is the only one of its size, up to isomorphism.

Two questions from the literature are answered here.

- N. Kolev wrote in 2008: "So far nobody was able to check whether K_8 + C_5 + C_5 → (3,5)" ([arXiv:0806.1403](https://arxiv.org/abs/0806.1403)). It does. C. A. Wood was the first we know of to check it, in April 2013, with the SAT solver Minisat ([report](https://github.com/chris-wood/RamseyTheory/blob/c18ccb8a2ff95e4ac604ba36295d53b5ed6e23c1/doc/sat_evaluation/SATreport.tex), section "F_e(3,5;13) = 18"). Our proof is independent of his and is checked by Lean.
- N. D. Nenov asked in 2010 ([arXiv:1002.4332](https://arxiv.org/abs/1002.4332), Remark 4.3) whether K_7 + Q → (3,5), K_5 + C_5 + C_5 + C_5 → (3,5), K_11 + Q → (4,4) and K_9 + C_5 + C_5 + C_5 → (4,4), where Q is the complement of the circulant graph on 13 vertices with distances 1 and 5. The first is false: `K7_Q.json` has a colouring. The second is true. The fourth is true. The third is open.

## Where the graphs come from

Let R = R(a,b), a, b ≥ 3. S. Lin proved in 1972: if R(a,b) = R(a-1,b) + R(a,b-1), then K_{R-3} + C_5 → (a,b), and F_e(a,b;R) = R + 2. This applies to R(3,5) = 14 = 5 + 9 and R(4,4) = 18 = 9 + 9. Each further step replaces three vertices of the complete graph by a pentagon: the graph gets two vertices more, and its largest clique gets smaller by one. Theorem 1 is the second and third step for these two pairs. The fourth step fails for (3,5): K_2 + C_5 + C_5 + C_5 + C_5 has a colouring without a red K_3 and a blue K_5, see `K2_4C5.json`.

## Upper bounds

Let G = K_{R-3k} + C_1 + ... + C_k with pentagons C_i. G has R + 2k vertices, and its largest clique has R - k vertices.

**Lemma 1.** Let R(a,b) = R(a-1,b) + R(a,b-1), and let the edges of G be coloured without a red K_a and without a blue K_b. Then every vertex of K_{R-3k} sends one colour to all vertices of some pentagon.

*Proof.* Let v be a vertex of K_{R-3k}, A the set of its red neighbours and B the set of its blue neighbours. A contains no red K_{a-1} and no blue K_b, so a clique in A has at most R(a-1,b) - 1 vertices. In the same way a clique in B has at most R(a,b-1) - 1 vertices. Together the two clique numbers are at most R - 2.

In a join the clique numbers of the parts add up. The other vertices of K_{R-3k} contribute R - 3k - 1. If v sends both colours to a pentagon, the pentagon is divided into two non-empty sets. One of them contains an edge, because a pentagon is not bipartite. So the pentagon contributes at least 2 + 1 = 3. If this happens for all k pentagons, the sum is at least R - 3k - 1 + 3k = R - 1, a contradiction. ∎

The rest is finite. Suppose there is a colouring without a red K_a and a blue K_b. Put every vertex of K_{R-3k} into one of 2k classes: red to C_i, or blue to C_i. If a vertex fits several classes, take any one of them; classes may be empty. The colouring can be normalised without loss of generality:

- The vertices of K_{R-3k} can be renumbered, so only the sizes of the classes matter, up to exchanging the pentagons, and the colours if a = b.
- Look at the first non-empty class that belongs to C_i and at its colours towards the next pentagon C_{i+1}. This pentagon can be turned or reflected so that the greatest row of five colours that occurs in this class, over all its vertices and all ten positions, occurs in the standard position. Different i concern different pentagons.
- Last, inside every class the vertices are sorted so that their rows of colours towards the other pentagons are in lexicographic order. The program uses the first seven colours of a row.

There are 85 choices of the class sizes for K_8 + 2 C_5, 119 for K_12 + 2 C_5, 52 for K_5 + 3 C_5 and 185 for K_9 + 3 C_5. In each of them the conditions "no red K_a, no blue K_b" together with the normalisation contradict each other. `verify.py` writes these conditions down from the definition and checks a step-by-step refutation of each case:

    python3 folkman/verify.py                  ten seconds, standard library only: the graphs with two pentagons
    python3 folkman/verify.py --run 3 5 3      a few minutes, needs CaDiCaL
    python3 folkman/verify.py --run 4 4 3      about five core-hours, needs CaDiCaL

The refutations were found by the SAT solver CaDiCaL. They are not trusted; every step is recomputed. Those for the first two graphs are in `proofs/`. For the graphs with three pentagons they are too large for this repository, so the program finds them again and checks each step at once: 2.9 million steps for K_5 + 3 C_5, 130 million for K_9 + 3 C_5. As controls, the graph with one vertex less has a good colouring, which is checked from the definition; random colourings are normalised as described and must satisfy the normalisation; refutations with one step left out are refused.

Further checks. Two programs written by another AI system (Gemini 4 Neon) from the statements alone, without turning the pentagons, confirm all four parts of Theorem 1 and the colouring of K_7 + Q: `second_check.py` and `third_check.py`. The fourth part took `third_check.py` three and a half hours; all 185 cases were finished, none was cut off by a time limit. For K_8 + C_5 + C_5 we also checked the theorem in two ways without Lemma 1: by the 179 red graphs that K_8 allows (triangle-free, no blue K_5, up to isomorphism), and by a backtracking search over the ten vertices of the pentagons without a SAT solver.

## Lower bounds

The lower bounds are not ours. For R = R(a,b), S. Lin proved F_e(a,b;R-1) ≥ R + 4 in 1972, and N. D. Nenov proved F_e(a,b;R-2) ≥ R + 6 in 1981; both are contained in Theorem 8.1 of Nenov's paper of 2009 ([arXiv:0903.3812](https://arxiv.org/abs/0903.3812)), and its Remark 8.2 tells who proved which case. Lin conjectured that his inequality is always strict. Nenov disproved this in 1980 with three colours: F_e(3,3,3;16) = 21. The values 18 and 22 are examples with two colours. We repeat the argument.

If G → (a,b), then χ(G) ≥ R (Lin 1972). Otherwise colour the vertices of G properly with R - 1 colours, take an edge colouring of K_{R-1} without a red K_a and a blue K_b, and give every edge of G the colour of the edge between the colours of its ends. A clique of G goes to a clique of the same size, so there is no red K_a and no blue K_b.

**Theorem (Nenov 1983).** If χ(G) ≥ cl(G) + 2, then |V(G)| ≥ χ(G) + 4, with equality only for K_{χ-6} + C_5 + C_5. If χ(G) ≥ cl(G) + 3, then |V(G)| ≥ χ(G) + 6.

Nenov proved in 2010 that equality in the second part holds only for K_{χ-7} + Q and K_{χ-9} + C_5 + C_5 + C_5. If G has no K_{R-1} and G → (a,b), then χ(G) ≥ R ≥ cl(G) + 2, so |V(G)| ≥ R + 4. If G has no K_{R-2}, then |V(G)| ≥ R + 6. This gives 18, 22, 20 and 24, and also that the graphs are unique, for F_e(3,5;12) because K_7 + Q does not have the property.

The first inequality has a short proof, which we add because the paper of 1983 is hard to find.

*Proof of |V(G)| ≥ χ(G) + 4.* Let c = χ(G) and suppose |V(G)| ≤ c + 3. We show cl(G) ≥ c - 1. Take a proper colouring with c classes. Let T be the set of vertices that are alone in their class, and let X_1, ..., X_p be the other classes. The numbers |X_i| - 1 have a sum of at most 3, so p ≤ 3. T is a clique with c - p vertices, since two non-adjacent vertices of T could share a class.

Every X_i contains a vertex that is adjacent to all of T. Otherwise move each vertex of X_i into the class of a vertex of T that it is not adjacent to. The classes stay independent, because the vertices of X_i are not adjacent to each other, and there is one class less.

If p ≤ 2, then T, together with such a vertex if p > 0, is a clique with at least c - 1 vertices. Let p = 3. Then every X_i has two vertices. Let S be the set of all vertices of the X_i that are adjacent to all of T, and U the set of the others. If two vertices of S are adjacent, they form with T a clique with c - 1 vertices. So let S be independent. S meets every X_i, so |U| ≤ 3.

We find a proper colouring with at most c - 1 classes, a contradiction, or a clique with c - 1 vertices. Give S one class and keep the c - 3 classes of T. One vertex of U may have a class of its own, so it is enough to place all others of U into classes of T. A vertex of U can go into the class of any vertex of T that it is not adjacent to, and there is at least one. This settles |U| ≤ 2. Let |U| = 3. If two vertices of U can go into different classes of T, or if two non-adjacent vertices of U can go into the same class, we are done. Otherwise U is a triangle and there is one vertex t in T such that every vertex of U is adjacent to all of T except t. Then U and T without t form a clique with 3 + (c - 3) - 1 = c - 1 vertices. ∎

## What is not claimed

- Theorem 1 rests on a computation. We do not have a proof by hand. No mathematician has refereed it.
- F_e(3,5;13) = 18, F_e(4,4;17) = 22, the bound F_e(3,5;12) ≤ 20 and the colouring of K_7 + Q are proved in Lean 4 ([lean](lean)). The lower bounds 20 and 24 (Nenov), the uniqueness of the graphs and K_9 + C_5 + C_5 + C_5 → (4,4) are not in Lean.
- We looked for earlier proofs on 24 December 2026: the 94 records on Folkman numbers in zbMATH Open, both papers of Kolev, the paper of Nenov, A. Bikov's thesis ([arXiv:1806.09601](https://arxiv.org/abs/1806.09601)), arXiv, Zenodo, Crossref, DataCite, GitHub and Hexagon. We found none, and missed one: the report of C. A. Wood (2013) quoted above, which we learned of on 25 December 2026. Until then this page called 18 a new value. For the other three numbers we still know of no earlier proof. We have not seen the papers of Lin (1972) and Nenov (1983) themselves and quote them from Kolev and Nenov. If you know an earlier proof, please open an issue.

## Sources

- S. Lin, On Ramsey numbers and K_r-coloring of graphs, J. Combin. Theory Ser. B 12 (1972), 82–92.
- N. D. Nenov, On the Zykov numbers and some of its applications to Ramsey theory (in Russian), Serdica 9 (1983), 161–167.
- N. Kolev, New upper bound for the edge Folkman number F_e(3,5;13), Serdica Math. J. 34 (2008), 783–790.
- N. D. Nenov, On the vertex Folkman numbers F_v(2,...,2;q), Serdica Math. J. 35 (2009), 251–272, [arXiv:0903.3812](https://arxiv.org/abs/0903.3812). Theorem 8.1: the lower bounds 18, 20, 22 and 24.
- N. D. Nenov, Chromatic number of graphs and edge Folkman numbers, 2010, arXiv:1002.4332.
- N. Kolev, Bounds on some edge Folkman numbers, 2011, [arXiv:1001.1905](https://arxiv.org/abs/1001.1905). Theorem 2: F_e(4,4;17) ≤ 25, with the graph K_12 + Q.
- C. A. Wood, report on SAT solvers for arrowing problems (advisor S. Radziszowski), 2013, [in the repository RamseyTheory](https://github.com/chris-wood/RamseyTheory/blob/c18ccb8a2ff95e4ac604ba36295d53b5ed6e23c1/doc/sat_evaluation/SATreport.tex).

The question about K_8 + C_5 + C_5 came from the review of Kolev's paper in zbMATH Open; Gemini 4 Neon picked it out of a list of forgotten questions. Claude Opus 5.6 found and wrote the proofs and the programs for the BIOS × Delirium Research Lab, 24 December 2026.
