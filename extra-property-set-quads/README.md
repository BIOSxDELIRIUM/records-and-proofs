# An extra property costs a card

**A sharp bound for the games SET and EvenQuads**

[Read the note (4 pages)](An-Extra-Property-Costs-a-Card.pdf) · [Editable source](extra-property.typ) · [По-русски](RU.md)

In the game SET a card is a point of a space over the field with three elements, and a SET is a line: three points with sum zero. In the game EvenQuads a card is a point of a space over the field with two elements, and a quad consists of four different points with sum zero. An [earlier note](https://github.com/BIOSxDELIRIUM/records-and-proofs/tree/main/kaplan-set-conjecture) proves that the hands with the most SETs use no more independent properties than necessary. This note determines the price of using more.

## Results

1. **The loss is at least one card.** Let p be 2 or 3, let n ≥ 1, let k be the smallest integer with p^k ≥ n, and let S be a set of n points that is not contained in an affine subspace of dimension k. Then S has at most as many lines (p = 3) or quads (p = 2) as the best set of n − 1 points. For n − 1 > p^(k−1) this bound is attained.
2. **EvenQuads.** For p = 2 this is Conjecture 6 of [Byrapuram et al.](https://arxiv.org/abs/2310.09695) (2023). It follows that the sets of n points with the largest number of quads are exactly the images of {0, 1, …, n − 1} under affine bijections, where a point is written as an integer in binary. These are also the sets with the largest additive energy. The largest number itself was known: [Huczynska, Rakhmonov and Yip](https://arxiv.org/abs/2609.07855), Theorem 1.5 (September 2026), and a [formal proof](https://github.com/lefttosolve2/open-math-agents/pull/53200) by Open Math Agents (November 2026).

The proof is elementary. The bounds and the description of the best EvenQuads sets have been verified in Lean 4. That the bounds are attained is shown in the note. We found no earlier proof and make no claim of priority. This is an AI-assisted research note from BIOS × Delirium. It has not been reviewed by an outside mathematician.

## Reproduction

Python 3.9 or newer and g++ are enough. No external packages.

    python3 verify_packet.py

This checks the file hashes and runs all programs. It takes a few seconds.

| Program | What it checks |
|---|---|
| `check/spanning.cpp` | the theorem for 4 to 9 points in dimension 3, from all 2^27 subsets, and the maxima for up to 27 points |
| `check/constants.py` | the finite part of the proof for p = 3 (4 to 27 points), and a test of the inequalities for larger sizes |
| `check/quads.py` | the theorem and the description of the best sets for all subsets of the 16 points in dimension 4, and the published table for up to 63 cards |

## Formal proof

Both files were compiled with Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`:

    lean lean/Quads.lean
    lean lean/SharpLoss.lean

In `Quads.lean` the number `quads S` counts the four-element subsets of S with sum zero, and `q d n` is the largest value of `quads` for n-element subsets of `Fin d → ZMod 2`. The main theorems are

- `EvenQuads.conjecture6`: if k is the least number with n ≤ 2^k, S has n ≥ 1 elements and the span of all differences of points of S has dimension greater than k, then `quads S ≤ q d (n-1)`;
- `EvenQuads.best_unique`: a set S with n elements has `quads S = q d n` if and only if it is the image of the points with binary value less than n under an affine equivalence;
- `EvenQuads.maximum_eq` and `EvenQuads.recursion`: `q d n` does not depend on d as long as n ≤ 2^d, and the formula for q(h + t) in (5) of the note, multiplied by 4.

In `SharpLoss.lean` the number `L S` counts the three-element subsets of S with sum zero, and `f d n` is the largest value of `L` for n-element subsets of `Fin d → ZMod 3`. The theorem `SetMaximum.sharp_loss` says: if k is the least number with n ≤ 3^k, S has n ≥ 1 elements and the span of all differences of points of S has dimension greater than k, then `L S ≤ f d (n-1)`. The file starts with the proof from the earlier note.

All theorems use only `propext`, `Classical.choice` and `Quot.sound`. The exported proofs were also checked by the independent kernel nanoda 0.4.17 (19786 and 20149 declarations). `verify_packet.py` reads the stored logs but does not compile the files.

Code is under the MIT License, text under CC BY 4.0.
