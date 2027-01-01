# The runner-up to the star

**A conjecture on distance-unbalancedness of trees**

[Read the note (3 pages)](The-Runner-Up-to-the-Star.pdf) · [Editable source](runner-up.typ) · [По-русски](RU.md)

Two vertices of a tree compete for votes: every vertex votes for the closer one, and a vertex at equal distance abstains. The distance-unbalancedness of the tree is the sum of the absolute differences between the two results over all pairs of vertices. The star has the smallest value among all trees with n ≥ 5 vertices ([Kramer and Rautenbach](https://arxiv.org/abs/2012.12786), 2021). Which tree comes second?

## Result

**Every tree with n ≥ 5 vertices that is not a star has distance-unbalancedness at least ⌈3(n − 2)²/2⌉. Equality holds for exactly one tree: two equal stars whose centres are joined by an edge if n is even and by a path of length two if n is odd.**

This is Conjecture 4.3 of Š. Miklavič and P. Šparl, [Distance-unbalancedness of graphs](https://arxiv.org/abs/2011.01635) (2021). They checked it for at most 15 vertices. The proof is elementary and uses only the pairs at distance at most four.

We found no earlier proof and make no claim of priority. This is an AI-assisted research note from BIOS × Delirium. It has not been reviewed by an outside mathematician.

## Reproduction

Python 3.9 or newer is enough. No external packages.

    python3 verify_packet.py

This checks the file hashes and runs `check/trees.py`, which takes less than half a minute. The program generates all trees with 5 to 16 vertices, computes the distance-unbalancedness from the definition and checks the theorem, the identity (1) and Lemma 2 of the proof for every tree.

Code is under the MIT License, text under CC BY 4.0.
