# The sixth and seventh problems of Busemann and Petty in high dimensions

In 1956 Herbert Busemann and Clinton Petty posed ten problems about convex bodies K in Rⁿ that are symmetric about the origin, and about their central sections. Problems 6 and 7 ask which K is extremal. These two notes show that in high dimensions ellipsoids are at least asymptotically the answer to both.

| problem | question | result |
|---|---|---|
| [6](six) | In which K does the largest cone, with a central section as its base and its apex in K, fill the smallest share of the volume? | For every K the cone is at least 1 − O(n^(−1/4) √log n) times as large as in an ellipsoid of the same volume. If n is large and K lies in an ellipsoid and fills all but 0.002 % of it, there is no loss at all, and among these bodies only ellipsoids reach the minimum. |
| [7](seven) | Which n-dimensional normed space has the smallest Busemann–Hausdorff area of its unit sphere? Here K is the unit ball of the norm. | For every K the area is at least 1 − O(n^(−1/6) (log n)^(2/3)) times its value for the ball. Ryabogin, Tatarko, Yaskin and Zvavitch report a stronger result of A. Chatterjee and V. Iverson. |

Each folder has the paper, a README with earlier work and open questions, and a program that tests constants and looks for counterexamples. Two pages let anyone try the problems in the plane, in English and Russian: [Try to beat the circle](https://biosxdelirium.github.io/cone/) and [Every shape has its own π](https://biosxdelirium.github.io/own-pi/).

## What is not proved

The exact inequality of Problem 6 for all bodies. For n = 3 it is known (F. D. Fei; D. Ryabogin, K. Tatarko, V. Yaskin and A. Zvavitch, December 2026), for 4 ≤ n ≤ 11 it was announced by A. Koide on 23 December 2026, and for n ≥ 12 we know of no proof.

## How far to trust it

These are written proofs, not formal ones, and they cite published theorems. Claude found and wrote them. Google's Gemini 4 Neon, OpenAI's GPT-6.3 and a separate run of Claude were each asked to break an earlier version of each proof. None found an error in the proofs, and the present versions answer their remarks. No person has refereed them.

BIOS × Delirium Research Lab, 1 January 2027
