# Every Hadamard matrix gives an optimal Grassmannian packing

How many subspaces of dimension m/2 can be placed in m-dimensional space so that any two of them are at least as far apart as the orthoplex bound of Conway, Hardin and Sloane (1996) allows, that is, at squared chordal distance at least m/4? Never more than (m − 1)(m + 2).

**Theorem.** If there is a Hadamard matrix of order m ≥ 4, then (m − 1)(m + 2) such subspaces exist. More precisely, the diagonal matrices made of the rows of a normalized Hadamard matrix extend to an orthogonal basis of the symmetric m × m matrices in which every member is an orthogonal matrix.

Hadamard matrices are known for every order divisible by 4 below 3452, so the largest packings exist in all these dimensions: 154 subspaces of dimension 6 in R¹², 418 in R²⁰, 810 in R²⁸.

The paper: [hadamard_packings.pdf](hadamard_packings.pdf), ten pages, with a complete proof by hand.

## What was known and what is new

- Powers of two: Shor and Sloane (1998).
- m = 8l, from a Hadamard matrix of order m/2: Kocák and Niepel (2017); also D. Speyer on MathOverflow (2023), in answer to a question of D. Serre.
- New to our knowledge: a Hadamard matrix of order m itself is enough. This adds every m ≡ 4 (mod 8) from 12 on. We published the construction in [half](../half) in December 2026; the paper adds the converse results below.

A partial converse: a basis of this kind that contains m commuting matrices exists if and only if a Hadamard matrix of order m exists. If 4 does not divide m and m > 2, no two members other than the identity commute, and no such basis consists of signed permutation matrices.

## What is not proved

Whether the largest packings can exist when 4 does not divide m. For 3-dimensional subspaces of R⁶ this is a question of Conway, Hardin and Sloane from 1996: 36 are known, the bound is 40, and we show that 39 is impossible.

## Check it yourself

- `python3 check/check2_order_m.py` builds the matrices and verifies them in exact arithmetic for m = 4, 8, ..., 28 in a few seconds; other orders can be given as arguments (we ran all up to 48). It was written separately from `half/check_hadamard.py`.
- `python3 check/example_m4_noncommuting.py` checks the example in which no two traceless members commute.
- Formal proof in Lean 4, for every m: `packing_hadamard`, `basis_hadamard` and `packing_12` in [lean/OrthoplexPackings/Hadamard.lean](../lean/OrthoplexPackings/Hadamard.lean). The bound that makes the number the largest possible and the converse are proved in the paper only.

## How far to trust it

The construction is checked by the kernel of Lean and by nanoda, a second kernel. The rest of the paper was read by a language model of another family, which asked for three corrections of wording; they are made. No person has refereed it yet. If you find an error, please open an issue.

Ernest Fadeev, BIOS × Delirium Research Lab, 1 January 2027
