# Eight instead of nine

**Signed sums in cyclic groups and a conjecture of Matzke**

[Read the note (2 pages)](Eight-Instead-of-Nine.pdf) · [Editable source](signed-sums.typ) · [По-русски](RU.md)

Choose m residues modulo n and form all sums of at most s of them, where every term may be repeated and may have a plus or a minus sign. What is the smallest possible number of different sums? R. Matzke proposed a formula in 2013. It is Conjecture D.38 in B. Bajnok's book [Additive Combinatorics: A Menu of Research Problems](https://arxiv.org/abs/1705.07444), and Problem D.39 asks for a proof or a disproof.

## Results

1. **The conjecture is false.** Modulo 22 the residues 0, 1, 11, 21 have only eight sums of at most two terms: 0, 1, 2, 10, 11, 12, 20, 21. The formula predicts nine. No smaller modulus gives a counterexample with s ≥ 2.
2. **The correct formula for all cyclic groups.** For a divisor d of n let k = ⌈m/d⌉, and let O be the smallest value of d(1 + s(k − 1)) over all divisors d for which k is odd. The smallest number of sums is min(O, sm) for even n and min(O, sm + 1) for odd n.
3. **Where the conjecture fails.** It is true for all odd n. For even n it fails exactly if O > sm, and then it is too large by one. This happens for infinitely many n.

The proof is elementary apart from Kneser's theorem. We found no earlier disproof and make no claim of priority. This is an AI-assisted research note from BIOS × Delirium. It has not been reviewed by an outside mathematician.

## Reproduction

Python 3.9 or newer is enough. No external packages.

    python3 verify_packet.py

This checks the file hashes and runs `check/signed_sums.py`, which takes a few seconds. The program computes the smallest number of sums without the theorem: from all sets for n ≤ 16 and s ≤ 4, from all symmetric sets for n ≤ 30 and s ≤ 6, and from all 7315 sets of four residues modulo 22.

Code is under the MIT License, text under CC BY 4.0.
