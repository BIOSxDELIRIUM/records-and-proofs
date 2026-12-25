# How many cycles can a 2-factorization of K_v have? The last eight cases

Let v ≥ 3 be odd. A 2-factorization of the complete graph K_v splits its edges into (v-1)/2 spanning subgraphs, each a union of disjoint cycles through all points. The total number of cycles lies between (v-1)/2, when each factor is one cycle, and M_v = (v-1)/2 · ⌊v/3⌋.

M. J. Grannell and A. Rosa proved in 1999 that for odd v ≥ 11 every number between these bounds occurs, except possibly M_v - 1 for v = 23, 25, 29, 31, 33, 35, 37, 39. They wrote that they believe there is no exception ([authors' copy](https://grannell.net/Papers/CYCLES.pdf)); the [review](https://zbmath.org/1286743) calls this a conjecture.

**Theorem.** There is none. For each of these eight v there is a 2-factorization of K_v with exactly M_v - 1 cycles. So with the theorem of Grannell and Rosa, for every odd v ≥ 11 every number of cycles from (v-1)/2 to M_v occurs.

    python3 cycle-spectrum/verify.py          less than a second, standard library only

| v | 23 | 25 | 29 | 31 | 33 | 35 | 37 | 39 |
|---|---|---|---|---|---|---|---|---|
| M_v - 1 | 76 | 95 | 125 | 149 | 175 | 186 | 215 | 246 |

The 2-factorizations are in `factorizations.json`, as lists of cycles. The program checks from the definition that every factor consists of disjoint cycles through all points, that every edge occurs once, and the number of cycles.

## How they were found

**v = 25, 33, 37, 39.** We look for a 2-factorization with an automorphism of order 3 that fixes f points, f = 7 for v = 25, 37 and f = 9 for v = 33, 39.

- An edge between two fixed points lies in a factor that is mapped to itself. So (f-1)/2 factors are fixed, and on the fixed points they form a 2-factorization of K_7 into three copies of a triangle and a 4-cycle, or of K_9 into triangles.
- On the other points the fixed factors consist of triangles, and in one of them two triangles are replaced by a hexagon. This is the factor with one cycle less.
- The other factors come in threes. For v = 25, 37, 33, 39 this leaves 3, 5, 4, 5 factors to find. Each consists of f triangles with one fixed and two moved points, one 4-cycle of moved points if f = 7, and triangles of moved points. Together they have to contain one edge from each remaining orbit of edges. `search.cpp` finds them by simulated annealing: it exchanges two moved points in a factor and counts the orbits that are missing. It prints each factor as a list of edges.

      g++ -O3 -o search cycle-spectrum/search.cpp && ./search 25 60 1

It takes seconds for v = 25 and 33 and minutes on a few cores for v = 37 and 39.

**v = 23, 29, 31, 35.** For v = 23, 29, 35 one starts from a 2-factorization with M_v cycles and a cyclic automorphism group and exchanges the edges of a closed walk between two factors. For v = 31 an automorphism of order 7 was used.

## One more open case: 47 cycles of length 8 in K_33

S. Küçükçifçi determined in 2000 which numbers of 8-cycles occur in 2-factorizations of K_n for odd n, "with the possible exception" of 47 for n = 33 ([Australas. J. Combin. 22, 201–218](https://ajc.maths.uq.edu.au/pdf/22/ajc-v22-p201.pdf)); 48 is the largest possible number.

**Theorem.** There is a 2-factorization of K_33 with exactly 47 cycles of length 8. So for odd n every number of 8-cycles from 0 to the obvious maximum occurs.

The points are ∞ and the residues modulo 32. Start with the 2-factor

    F = (∞ 12 6 19 4 20 3 22 28) (0 5 7 30 27 31 24 10) (1 2 13 25 17 18 29 9) (8 15 11 14 23 21 16 26)

It is mapped to itself by adding 16, and each difference 1, ..., 15 occurs in it on two edges, 16 on one. So F, F + 1, ..., F + 15 is a 2-factorization of K_33, with 3 · 16 = 48 cycles of length 8. Now replace F and F + 8 by

    (∞ 4 20 3 22 19 6 12 28) (0 5 7 30 27 31 24 10) (1 2 13 25 17 18 29 9) (8 15 11 14 23 21 16 26)
    (2 16 23 19 4 30 11 28 22 31 29 24) (0 7 3 6 15 13 8 18) (1 21 10 9 17 5 26 25) (∞ 12 27 14 20)

These have together the same edges as F and F + 8, but only 5 cycles of length 8 instead of 6. `verify.py` checks this too; the data are in `eight-cycles-33.json`. The search took less than a second: random choices for F, then exchanging the edges of closed walks between two factors.

## What is not claimed

No mathematician has read this page. The nine 2-factorizations stand on their own; the last sentence of the first theorem also needs the theorem of Grannell and Rosa, that of the second the theorem of Küçükçifçi, and we did not check their proofs. The eight open cases are in the table after their Theorem 5.1, with the same numbers as above.

We looked for an earlier solution on 25 December 2026 (zbMATH, OpenAlex, arXiv, Zenodo, Crossref, DataCite, the names and descriptions of GitHub repositories, web search) and found none. A search for exact phrases inside files on GitHub found nothing on these questions either. Of three works with similar titles we could not read the full text: B. Stevens, The anti-Oberwolfach solution: pancyclic 2-factorizations of complete graphs (2003); D. Fronček and B. Stevens, Pancomponented 2-factorizations of complete graphs (2005); S. Küçükçifçi, Cycles in 2-factorizations of K_n (2002). As far as abstracts and related papers show, they treat the lengths of the cycles, the number of cycles in the single factors, and the number of 8-cycles. For 8-cycles in K_2n without a 1-factor two more cases are open, probably named in S. Küçükçifçi, Utilitas Math. 61 (2002), 225–237, which we have not read. If you know an earlier solution, please open an issue.

## Source and credit

M. J. Grannell and A. Rosa, Cycles in 2-factorizations, J. Combin. Math. Combin. Comput. 29 (1999), 41–64.

S. Küçükçifçi, The number of 8-cycles in 2-factorizations of K_n, Australas. J. Combin. 22 (2000), 201–218.

Gemini 4 picked the question out of reviews in zbMATH Open and solved v = 23, 29, 31, 35; Claude Opus 5.6 solved v = 25, 33, 37, 39 and the case of 47 cycles of length 8, checked all nine and wrote the page, which Gemini 4 reviewed, for the BIOS × Delirium Research Lab, 25 December 2026.
