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

## What is not claimed

No mathematician has read this page. The eight 2-factorizations stand on their own; the last sentence of the theorem also needs the theorem of Grannell and Rosa, whose proof we did not check. The eight open cases are in the table after their Theorem 5.1, with the same numbers as above.

We looked for an earlier solution on 25 December 2026 (zbMATH, OpenAlex, arXiv, Zenodo, Crossref, DataCite, the names and descriptions of GitHub repositories, web search) and found none. The search inside files on GitHub did not answer. Of three works with similar titles we could not read the full text: B. Stevens, The anti-Oberwolfach solution: pancyclic 2-factorizations of complete graphs (2003); D. Fronček and B. Stevens, Pancomponented 2-factorizations of complete graphs (2005); S. Küçükçifçi, Cycles in 2-factorizations of K_n (2002). As far as abstracts and related papers show, they treat the lengths of the cycles, the number of cycles in the single factors, and the number of 8-cycles. If you know an earlier solution, please open an issue.

## Source and credit

M. J. Grannell and A. Rosa, Cycles in 2-factorizations, J. Combin. Math. Combin. Comput. 29 (1999), 41–64.

Gemini 4 picked the question out of reviews in zbMATH Open and solved v = 23, 29, 31, 35; Claude Opus 5.6 solved v = 25, 33, 37, 39, checked all eight and wrote the page, which Gemini 4 reviewed, for the BIOS × Delirium Research Lab, 25 December 2026.
