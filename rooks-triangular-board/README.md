# Three rooks on a triangle

**How many rooks guard a triangular board?**

[Read the note (5 pages)](Three-Rooks-on-a-Triangle.pdf) · [Editable source](three-rooks.typ) · [По-русски](RU.md)

On a triangular board with hexagonal cells a rook moves along the rows in all three directions. Let γ(n) be the smallest number of rooks that attack or occupy every cell of the board with n + 1 cells on each side. This is the domination number of the simplicial rook graph SR(3, n). [Ahadi, Mollahajiaghaei and Dehghan](https://arxiv.org/abs/2102.00535) (2022) conjectured that the cells (i, i, n − 2i) form a smallest set, which would mean γ(n) = ⌊n/2⌋ + 1.

## Results

1. **Bounds for all n:** 3(n + 1)/7 ≤ γ(n) ≤ 11n/24 + 2. The proof of the lower bound takes half a page. Rounded up, it is the exact value for 19 of the 24 numbers n ≤ 23.
2. **A better lower bound for large n:** γ(n) ≥ cn − 3/7 with c = (10 + √10)/30 = 0.4387… This lower bound is also proved in Lean 4 (`lean/RookBoard.lean`, theorem `Rooks.board_bound`). The constant of the upper bound is 11/24 = 0.4583…
3. **The conjecture is false for every even n ≥ 6 and every odd n ≥ 19.** This follows from earlier results of S. Wagon and R. Pratt ([2013](https://stanwagon.com/potw/fall13/p1166.html)), which the authors of the conjecture do not mention. For n = 6 three rooks are enough, (0, 2, 4), (2, 4, 0), (4, 0, 2), and the conjecture says four. By known values it is true for all other n.

The values of γ(n) for n ≤ 23 were known before. They are the sequence [A229803](https://oeis.org/A229803) of the OEIS (S. Wagon, 2013, with values by R. Pratt and W. H. Bird), and they already contradict the conjecture. A. Burger, H. Harborth and H. Nienborg (Geombinatorics 34, 2024) and H. Harborth and H. Nienborg (Geombinatorics 36, 2026) published papers on bounds for the same number. We had no access to them and do not know how their bounds compare with ours. We make no claim of priority. We do not know the limit of γ(n)/n.

This is an AI-assisted research note from the BIOS × Delirium Research Lab. It has not been reviewed by an outside mathematician.

## Reproduction

Python 3.9 or newer is enough. No external packages.

    python3 verify_packet.py

This checks the file hashes and runs two programs, which takes about 20 seconds. `check/rooks.py` builds the sets of rooks for all n ≤ 400 and checks every cell, compares the bounds with the computed values, and confirms these values for n ≤ 8 by a complete search. `check/bound.py` tests the lemmas behind the better lower bound in exact arithmetic.

The Lean file needs Lean 4.36.0 and Mathlib. It contains no `sorry`, and the theorem depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`. The independent kernel `nanoda` checked 14,104 declarations without errors.

Code is under the MIT License, text under CC BY 4.0.
