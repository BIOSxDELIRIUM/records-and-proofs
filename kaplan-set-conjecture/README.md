# More properties never give more SETs

**A proof of Kaplan's conjecture on lines in ternary space**

[Read the note (5 pages)](More-Properties-Never-Give-More-SETs.pdf) · [Editable source](kaplan-lines.typ) · [По-русски](RU.md)

A card of the game SET has four properties with three values each, so it is a point of a four-dimensional space over the field with three elements, and a SET is a line: three points with sum zero. What is the largest number of SETs among n cards, and could cards with more than four properties do better?

N. Kaplan conjectured in 2012 that they could not ([Conjecture 2012.1](https://arxiv.org/abs/1406.3558)). [Luna, Ganesh and Stevens](https://arxiv.org/abs/2612.49715) proved this for at most 27 cards in December 2026. Here is a proof for every number of cards.

## Results

1. **Kaplan's conjecture is true.** Let n ≥ 1, and let k be the smallest integer with 3^k ≥ n. For all d ≥ k the largest number of lines among n points of the d-dimensional space is the same. Moreover, every set of n points with the largest number of lines lies in an affine subspace of dimension k. The proof is elementary. It has been verified in Lean 4 (`lean/SetMaximum.lean`).
2. **The deck of 81 cards.** The largest number of SETs among n cards for every n up to 81, with an explicit set of cards for each n. For n from 28 to 81 the upper bounds use a computation. Some values: 12 cards 14 SETs, 27 cards 117, 40 cards 167, 54 cards 342, 81 cards 1080.

We found no earlier proof for all n and make no claim of priority. This is an AI-assisted research note from BIOS × Delirium. It has not been reviewed by an outside mathematician.

## Reproduction

Python 3.9 or newer and g++ are enough. No external packages.

    python3 verify_packet.py

This checks the file hashes and runs all programs. It takes less than a minute and about 300 MB of memory.

| Program | What it checks |
|---|---|
| `check/all_subsets.cpp` | the maxima in dimension 3, from all 2^27 subsets |
| `check/lemmas.py` | the inequalities of Section 3 with exact values for h = 3, 9, 27 (a test, the proof does not need it) |
| `check/deck.cpp` | the upper bounds for 48 to 60 cards, by a complete search |
| `check/deck.py` | the explicit sets, and the upper bounds for 28 to 47 and 61 to 81 cards |

`data/maxima.txt` has one line for every n from 0 to 81: n, the number of SETs, and the cards as four digits 0, 1, 2.

## Formal proof

The file `lean/SetMaximum.lean` was compiled with Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`:

    lean lean/SetMaximum.lean

`L S` is the number of three-element subsets of S with sum zero and `f d n` the largest value of `L` for n-element subsets of `Fin d → ZMod 3`. The main theorems are

- `SetMaximum.kaplan_span`: if k is the least number with n ≤ 3^k, d ≥ k, and S has n ≥ 1 elements and `L S = f d n`, then `vectorSpan` of S, the span of all differences of points of S, has dimension k. This is the dimension of the affine span;
- `SetMaximum.maximum_eq`: `f d n = f k n` whenever k ≤ d and n ≤ 3^k.

They use only `propext`, `Classical.choice` and `Quot.sound`. The exported proofs were also checked by the independent kernel nanoda 0.4.17 (19981 declarations). The table for the deck of 81 cards is not part of the formal proof. `verify_packet.py` reads both stored logs but does not compile the file.

Code is under the MIT License, text under CC BY 4.0.
