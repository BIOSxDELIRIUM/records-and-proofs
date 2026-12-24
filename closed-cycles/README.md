# Closed labelings of cycles: the last case

A closed labeling of the cycle C_n gives distinct elements x_0, ..., x_{n-1} of GF(2^d), for some d, to its vertices so that the sums x_i + x_{i+1} along the n edges are again exactly these n elements. For example, 1, 2, 3 is a closed labeling of C_3, because in GF(4) the sums are 3, 1, 2.

R. E. Jamison and D. Zheng showed in 1992 that closed labelings exist for n = 3, 7, 9, 10, 12, 13 and for all n ≥ 15, and that there are none for n = 4, 5, 6, 8 and, with a lengthy proof, for n = 11. The case n = 14 remained open ([Zbl 0794.05116](https://zbmath.org/0794.05116)).

**Theorem.** C_14 has no closed labeling. So C_n has a closed labeling if and only if n is not one of 4, 5, 6, 8, 11, 14.

    python3 closed-cycles/verify.py          two seconds, standard library only

The theorem is also proved in Lean 4, for every abelian group in which each element is its own inverse: [lean](lean).

## Proof

Only addition matters, so the labels are vectors over F_2. Indices are taken modulo n.

1. Neighbours have different labels, so 0 is not a sum along an edge, and therefore 0 is not a label. The n sums are distinct, so there is a permutation p with x_i + x_{i+1} = x_{p(i)} for all i, and p(i) is neither i nor i + 1.

2. Add these n equations. Every label occurs twice on the left and once on the right, so the sum of all labels is 0.

3. For a set v of indices let x(v) be the sum of the x_i with i in v. By 1 and by the distinctness of the labels, x(v) ≠ 0 if v has one or two elements. By 2 the same holds for the complements of these sets. Let F be a collection of sets v for which x(v) ≠ 0 is known. An equation says that x(r) = 0 for r = {i, i+1, p(i)}. Hence with v also the symmetric difference of v and r can be added to F. And p(i) = q is impossible if {i, i+1, q} is in F.

4. If x is a closed labeling, then so are its rotations and reflections. A rotation shifts the differences d_i = p(i) - i, and the reflection that keeps the edge {0,1} replaces d_0 by 1 - d_0 and permutes the other edges in the same way. Call the smaller one of d_i and 1 - d_i, both taken modulo n in {2, ..., n-1}, the kind of i. We can assume that 0 has the least kind and that d_0 is equal to it.

5. The program goes through all p. It always continues at the edge or the label with the fewest remaining possibilities. For n = 14 the search has 47,055 nodes and no solution. ∎

The same program confirms all results of Jamison and Zheng for n ≤ 13. Where it finds a solution, it prints a labeling and checks it from the definition. Two other programs use neither step 2 nor step 4: `plain.cpp`, and `second_check.py`, which another AI system (Gemini 4 Neon) wrote from the statement alone. Both find no permutation p for n = 14 and the same numbers for n = 3, ..., 13, namely 1, 0, 0, 0, 2, 0, 3, 4, 0, 24, 26.

## What is not claimed

The existence for n ≥ 15 is the theorem of Jamison and Zheng. We have not seen their paper, only its review, and take the definition from there; it reproduces their results for n = 3, ..., 13. We looked for later work on 25 December 2026 (arXiv, Zenodo, Crossref, DataCite, GitHub, Hexagon, Palomar, web search) and found none. If you know an earlier proof for n = 14, please open an issue.

## Source and credit

R. E. Jamison and D. Zheng, On closed cycles in GF(2^d), 1992, Zbl 0794.05116.

Gemini 4 Neon picked the question out of reviews in zbMATH Open; Claude Opus 5.6 found the proof and wrote the programs for the BIOS × Delirium Research Lab, 25 December 2026. No mathematician has refereed it.
