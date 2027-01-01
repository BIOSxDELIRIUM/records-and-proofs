# Diamonds and squares

**Two generators of a finite abelian group**

[Read the note (7 pages)](Diamonds-and-Squares.pdf) · [Editable source](two-generators.typ) · [По-русски](RU.md)

Take two elements g and h of a finite abelian group and all sums xg + yh with |x| + |y| ≤ s. The pairs (x, y) form a diamond. Turned by 45 degrees the diamond becomes a square, and questions about the sums become questions about a square and a lattice. The note answers thirteen problems, most of them with one short lemma on lattices, from B. Bajnok's book *Additive Combinatorics: A Menu of Research Problems* (2018, [arXiv:1705.07444](https://arxiv.org/abs/1705.07444)).

## Results

1. **Problems B.60, B.61, B.62.** All groups of rank two with two elements g, h such that every element is a sum xg + yh with |x| + |y| ≤ s. The case of the groups Z₂ × Z₂ₖ was proved before by [Ma and Zhang](https://doi.org/10.5281/zenodo.23931731) (2026).
2. **Directed version.** The largest order of a noncyclic group with two elements g, h such that every element is a sum xg + yh with x, y ≥ 0 and x + y ≤ s (s ≥ 2). Bajnok and Beatty describe the cases s ≢ 1 (mod 3) as open.
3. **Problems F.47, F.51, F.60.** All groups in which the largest t-independent set has exactly one element. For t ≡ 1 (mod 4), t ≥ 5, the size of the largest t-independent set in Zₙ is not monotone over even n (t = 5 is the case asked for).
4. **Problems C.52, A.18.** Zₙ contains two elements with 4r different sums of r signed terms if and only if n ≥ (r + 1)², except for even n < (r + 1)(r + 2) when r is odd.
5. **Conjecture C.53 of Day, Problem C.54.** For n ≥ 2r³ + 2r² + 2r + 1 there are three elements with 4r² + 2 different sums of r signed terms. The conjecture had 8r instead of 2r.
6. **Problems B.47, F.64, F.65, and F.67 for pairs.** All perfect pairs: {g, (2s + 1)g} in the cyclic group of order 2s² + 2s + 1, where g is a generator. In the language of perfect Lee codes this is a theorem of Qureshi and Costa (2013). All (2c − 1)-independent pairs in groups of the smallest possible order 2c².

We make no claim of priority. This is an AI-assisted research note from BIOS × Delirium. It has not been reviewed by an outside mathematician.

## Reproduction

Python 3.9 or newer is enough. No external packages.

    python3 verify_packet.py

This checks the file hashes and runs `check/pairs.py`, which compares the lemma and all six theorems with the definitions by brute force in small ranges (a few seconds). `python3 check/pairs.py big` uses larger ranges.

Code is under the MIT License, text under CC BY 4.0.
