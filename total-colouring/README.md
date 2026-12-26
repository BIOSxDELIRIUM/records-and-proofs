# Total colouring of the powers of cycles, k = 5, 6, 7

Put n points on a circle and join two of them if they are at most k steps apart: this is the graph C_n^k. A total colouring gives a colour to every vertex and every edge such that neighbours, edges with a common end, and a vertex and its edges get different colours. How many colours are needed?

At least 2k + 1, since a vertex has 2k edges. C. N. Campos and C. P. de Mello conjectured in 2007 ([review](https://zbmath.org/5142431)) that for n ≥ 2k + 2 this is enough, except when n is odd and n < 3(k + 1), where one more is needed. A. Zorzi, C. M. H. Figueiredo, R. C. S. Machado, L. M. Zatesko and U. S. Souza proved it for k = 3 and 4, and for every even k and for k = 5 and 7 they showed that all but finitely many n behave as conjectured ([Discrete Appl. Math. 323, 2022, 349–363](https://doi.org/10.1016/j.dam.2021.06.012)).

**Theorem.** The conjecture holds for k = 5, 6 and 7 and all n.

    python3 verify.py      less than a second, standard library

## Proof

**One colour more is needed** if n is odd and 2k + 2 ≤ n < 3(k + 1). Three vertices of one colour would leave three gaps of at least k + 1 steps, too much for the circle. So a colour is on s ≤ 2 vertices, and its edges are disjoint and miss these vertices, so there are at most (n - s)/2 of them. Together that is at most (n + 1)/2 vertices and edges for a colour. But 2k + 1 colours would have to reach all n(k + 1), and n(k + 1) - (2k + 1)(n + 1)/2 = (n - 2k - 1)/2 > 0.

**Enough colours.** Write a colouring as n rows, row i with the colour of vertex i and of its edges to i + 1, ..., i + k. `blocks.json` has blocks of rows of these lengths L:

| k | blocks with 2k + 1 colours | whole circles with 2k + 2 colours |
|---|---|---|
| 5 | 11, 12, 14, 16, 18 to 21 | 13, 15, 17 |
| 6 | 13, 14, 16, 18, 20 to 25 | 15, 17, 19 |
| 7 | 15, 16, 18, 20, 22, 24 to 29 | 17, 19, 21, 23 |

Each block closed to a circle is a correct colouring, and so is each circle of two blocks, for every ordered pair (`verify.py`). *Then every circle made of blocks is correct:* whether the colours at a vertex are right depends on 2k + 1 rows in a line, and as every block has at least 2k + 1 rows, these lie in at most two consecutive blocks. That place occurs in a circle that was tested.

The lengths in the second column and their sums give every n ≥ 2k + 1 except the numbers in the third: this holds for 2k + 1 numbers in a row, and then for all larger ones by adding blocks of length 2k + 1. For the exceptions the third column gives colourings with 2k + 2 colours. ∎

## What was known

Putting blocks together is the composition technique of the paper of 2022. *On Total Coloring of Some Classes of Regular Graphs* ([Taiwanese J. Math. 26, 2022](https://doi.org/10.11650/tjm/220105)) treats subfamilies. On 26 December 2026 we searched zbMATH, arXiv, Crossref, DataCite, Zenodo, GitHub and the web and found no earlier proof for k = 5, 6, 7. If you know one, please open an issue.

The blocks, and a complete proof in Lean, were found with Gemini 4. GPT-6.3-astra was asked to refute the result, compiled the Lean file, checked all orders up to 2048 with a program of its own and found the short proof above. The program here was written by Claude Opus 5.6. No mathematician has refereed it.
