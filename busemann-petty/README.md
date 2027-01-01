# The sixth and seventh problems of Busemann and Petty in high dimensions

In 1956 Herbert Busemann and Clinton Petty posed ten problems about convex bodies K in Rⁿ that are symmetric about the origin, and about their central sections. Problems 6 and 7 ask which K is extremal. For Problem 6 the answer in every dimension from 3 to 13 and in every sufficiently high dimension is the ellipsoid and only the ellipsoid: see [up-to-13](up-to-13) and [all-bodies](all-bodies). Two earlier notes show that ellipsoids are at least asymptotically the answer to both problems.

The [first note](six) predates the [all-bodies paper](all-bodies). Its statements about what remained open, including the claim that the general case was open for every n ≥ 12, describe the situation before the new proof.

| problem | question | result |
|---|---|---|
| [6, all bodies](all-bodies) | In which K does the largest cone, with a central section as its base and its apex in K, fill the smallest share of the volume? | In ellipsoids, and only in them, for every n ≥ N. The proof gives no value of N. |
| [6, up to 13](up-to-13) | The same question. | In ellipsoids, and only in them, for 3 ≤ n ≤ 13. The proof is computer-assisted, with public certificates. Dimensions 12 and 13 are new to our knowledge. |
| [6, first note](six) | The same question. | For every K the cone is at least 1 − O(n^(−1/4) √log n) times as large as in an ellipsoid of the same volume. If n is large and K lies in an ellipsoid and fills all but 0.002 % of it, there is no loss at all, and among these bodies only ellipsoids reach the minimum. |
| [7](seven) | Which n-dimensional normed space has the smallest Busemann–Hausdorff area of its unit sphere? Here K is the unit ball of the norm. | For every K the area is at least 1 − O(n^(−1/6) (log n)^(2/3)) times its value for the ball. Ryabogin, Tatarko, Yaskin and Zvavitch report a stronger result of A. Chatterjee and V. Iverson. |

Each of the two folders `six` and `seven` has the paper, a README discussing earlier work and a program that runs numerical checks. Two pages let anyone try the problems in the plane, in English and Russian: [Try to beat the circle](https://biosxdelirium.github.io/cone/) and [Every shape has its own π](https://biosxdelirium.github.io/own-pi/).

## What is not proved

For Problem 6, the published proof in high dimensions gives no explicit N, so together our papers leave 14 ≤ n < N uncovered, and to our knowledge the general case is open there. For n = 3 it is known (F. D. Fei; D. Ryabogin, K. Tatarko, V. Yaskin and A. Zvavitch, December 2026), and for 4 ≤ n ≤ 11 it is proved in a preprint by A. Koide of 23 December 2026, which we have not checked. Our own proof in [up-to-13](up-to-13) covers these dimensions independently and adds n = 12 and n = 13. Our note on Problem 7 proves asymptotic optimality. The stronger result reported above would give exact optimality in all sufficiently high dimensions. We have not seen the manuscript of Chatterjee and Iverson.

## How far to trust it

These are written proofs that cite published theorems. None has been formalized or refereed by a person. Claude found and wrote the two earlier notes in [six](six) and [seven](seven). Gemini 4 Neon, GPT-6.3 and separate runs of Claude reviewed earlier versions of those notes. The lab reports that the revisions address their comments. GPT-6.3 found and wrote the [all-bodies proof](all-bodies/README.md). Four fresh GPT-6.3 runs each reviewed one candidate proof. Claude Opus 5.5 and Gemini 4 Neon reviewed the final text, and their remarks are worked in. GPT-6.3 found the proof for [dimensions up to 13](up-to-13/README.md); separate runs of Claude Opus 5.5 refereed it and wrote the paper.

BIOS × Delirium Research Lab, 1 January 2027
