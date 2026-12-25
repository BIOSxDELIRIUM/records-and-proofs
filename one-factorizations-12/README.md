# One-factorizations of regular graphs with 12 vertices: the three missing numbers

A one-factorization of an r-regular graph splits its edges into r perfect matchings. Think of a league with 12 teams that plays only r of the 11 rounds: how many essentially different schedules are there?

P. Kaski and P. R. J. Östergård counted them for 12 teams in 2005 ([Electron. J. Combin. 12, #R2](https://doi.org/10.37236/1899)). Three entries of their Table 1 are question marks: "with the exception of k = 7, 8, 9, which remain open after this study". Here they are.

| r | isomorphism classes | labelled one-factorizations | |
|---:|---:|---:|---|
| 2 | 4 | 31,392,900 | as published |
| 3 | 157 | 34,809,597,900 | as published |
| 4 | 32,741 | 14,938,034,126,400 | as published |
| 5 | 5,122,910 | 2,440,861,376,184,000 | as published |
| 6 | 298,222,859 | 142,742,071,394,334,720 | as published |
| **7** | **5,609,408,667** | 2,686,340,359,838,361,600 | new |
| **8** | **28,915,372,208** | 13,849,128,087,343,718,400 | new |
| **9** | **32,275,061,928** | 15,458,211,455,933,030,400 | new |
| 10 | 5,794,885,778 | 2,775,108,817,859,051,520 | as published |
| 11 | 526,915,620 | 252,282,619,805,368,320 | as published |

This is a count, not a classification: we do not list the schedules, and the classification for r = 7, 8, 9 stays open. "As published" refers to the isomorphism classes.

## Check it

    python3 verify.py            the arithmetic from the table of fixed points, a second
    python3 verify.py --run      recounts every number from the definition first; a C++17 compiler, about two minutes on one core

## How it is counted

By Burnside's lemma the number of classes is the average, over all 12! permutations of the vertices, of the number of labelled one-factorizations that the permutation maps to themselves. That number depends only on the cycle type, and 12 has 77 cycle types. `counts.json` holds the 77 numbers for every r (types that fix nothing are left out).

Two programs computed them in different ways.

- `recount.cpp` goes through the graphs. It builds all graphs that are unions of k disjoint perfect matchings, k = 1, ..., 11, up to isomorphism, and counts their labelled one-factorizations on the way. For each graph it lists all automorphisms and counts what each of them fixes by an exact cover of the edges with orbits of perfect matchings.
- `first/` goes through the cycle types. It counts fixed one-factorizations directly for most of them, and for the six types of involutions by joining 5-regular graphs with their complements.

      rustc -O first/graphs.rs && ./graphs           # writes the 7,849 graphs of degree 5, minutes
      rustc -O first/count.rs                        # see main() for its modes

They were written by different AI models, share no code, and agree on all 770 numbers (77 types, r = 2, ..., 11). Both also give the known numbers for 6, 8 and 10 vertices, among them 396 for K_10 and 526,915,620 for K_12.

## What was known

- J. H. Dinitz, D. K. Garnick and B. D. McKay, *There are 526,915,620 nonisomorphic one-factorizations of K_12*, J. Combin. Des. 2 (1994) 273–285.
- P. Kaski and P. R. J. Östergård, *One-factorizations of regular graphs of order 12*, 2005: r ≤ 6 and r = 10, 11. For r = 7, 8, 9 they classified the uniform ones only.
- The same authors counted the one-factorizations of K_14 in 2009 without listing them ([J. Combin. Des. 17, 147–159](https://doi.org/10.1002/jcd.20188)). Counting instead of listing is their idea, not ours.

On 25 and 26 December 2026 we searched OEIS for all three numbers, zbMATH, arXiv, Crossref, Zenodo, the web, and read the titles of the 12 papers that Semantic Scholar lists as citing the paper of 2005. We found no earlier count. OpenAlex did not answer. If you know one, please open an issue.

Found with Gemini 4, recounted with Claude Opus 5.5. No mathematician has refereed it.
