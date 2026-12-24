# Three Steiner triple systems with a common flower: the last 26 cases

A Steiner triple system STS(v) is a set of triples of v points such that every pair of points lies in exactly one triple. The flower at a point x is the set of all triples that contain x; in an STS(2r+1) it has r triples. J(r) denotes the set of all k for which there are three STS(2r+1) on the same points such that any two of them have exactly the same k + r triples in common, and r of these are a common flower.

H. Amjadi and N. Soltankhah determined J(r) in 2020 for all possible r, that is r ≡ 0, 1 (mod 3), except for 26 pairs (r,k) that they left undecided: k = 6 for r = 6, k = 9, 14, 15 for r = 7, k = 4, 6, 7, 9, 11, 34, 35 for r = 9, and k = 1, ..., 15 for r = 24 ([arXiv:1908.06679](https://arxiv.org/abs/1908.06679), Theorems 12, 13, 14, 17 and 20).

**Theorem.** All 26 cases occur. The systems are in `systems.json`.

    python3 flower-intersections/verify.py          one second, standard library only

Together with the results of Amjadi and Soltankhah this gives J(r) for every r:

| r | J(r) |
|---|---|
| 3 | {4} |
| 4 | {0, 8} |
| 6 | {0, ..., 7} ∪ {20} |
| 7 | {0, ..., 16} ∪ {22, 28} |
| r ≥ 9, r ≡ 0, 1 (mod 3) | {0, ..., m} without m-1, m-2, m-3, m-4, m-5, m-7, where m = 2r(r-1)/3 |

So for r ≥ 9 every k occurs that is not excluded for trivial reasons.

## How the systems were found

Without the flower, an STS(2r+1) is a set of triples that covers every pair of the 2r other points exactly once, except the r pairs {2i, 2i+1}. For r = 6, 7 and 9 the three systems and the condition on their intersections were written as a Boolean formula and given to the SAT solver CaDiCaL; the longest case took one minute. The same program gives J(4) = {0, 8} and finds systems for all other k in J(6). For r = 24 a random system A was built by D. R. Stinson's hill-climbing method, k of its triples were kept, and two more systems were climbed that contain these k triples and avoid all others used before.

None of this has to be trusted: `verify.py` checks the 26 triples of systems from the definition. A second checker, written by another AI system (Gemini 4 Neon) from the definition alone, accepts them too.

## What is not claimed

The values of J(r) in the table use the theorems of Amjadi and Soltankhah and the earlier results they quote. We looked for later work on 25 December 2026 (arXiv, Zenodo, Crossref, DataCite, GitHub, Hexagon, Palomar, web search) and found none on these cases. If you know an earlier solution, please open an issue.

## Source and credit

H. Amjadi, N. Soltankhah, The 3-way flower intersection problem for Steiner triple systems, Discrete Math. Theor. Comput. Sci. 22:1 (2020), #5.

Gemini 4 Neon picked the question out of reviews in zbMATH Open; Claude Opus 5.6 found the systems and wrote the programs for the BIOS × Delirium Research Lab, 25 December 2026.
