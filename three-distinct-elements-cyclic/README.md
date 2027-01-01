# Thirty-nine instead of forty

**Sums of three distinct elements in cyclic groups**

[Read the note (3 pages)](Thirty-Nine-Instead-of-Forty.pdf) · [Editable source](thirty-nine.typ) · [По-русски](RU.md)

How few residues modulo n can be sums of three distinct elements of a set with m residues? B. Bajnok gave an upper bound for all n and m in 2013 and checked by computer that it is exact for n ≤ 40. Later he conjectured that it is always the exact minimum (Conjecture D.56 in his book *Additive Combinatorics: A Menu of Research Problems*, [arXiv:1705.07444](https://arxiv.org/abs/1705.07444)).

## Results

1. **The conjecture is false.** The 16 residues 0, 41, 82, 123, 164, 205, 246, 287, 328, 369, 1, 83, 165, 247, 288, 370 modulo 410 have only 39 sums of three distinct elements. The conjectured minimum is 40.
2. **The exact minimum for two infinite families.** For n = 10q, m = 16 and a prime q ≥ 41 it is 39. For n = 15q, m = 23 and a prime q ≥ 61 it is 59, and the conjecture says 60. In both cases there is only one extremal set up to the maps x → ax + b with gcd(a, n) = 1.
3. **A general upper bound** with some full cosets of a subgroup and a part of one more coset.

The corresponding conjecture for sums of two distinct elements was refuted by [A. Romman](https://github.com/aliromman/math/tree/main/conjectures/BajnokRestrictedMinimum) in November 2026 with a set of the same kind, which was our starting point. We found no earlier counterexample for three summands and make no claim of priority. This is an AI-assisted research note from BIOS × Delirium. It has not been reviewed by an outside mathematician.

## Reproduction

Python 3.9 or newer is enough. No external packages.

    python3 verify_packet.py

This checks the file hashes and runs `check/triples.py` (about two seconds): the counterexample, the lower bound for all partitions, the extremal sets and the smallest modulus for this construction.

Code is under the MIT License, text under CC BY 4.0.
