# The last five groups

**Sets whose subset sums do not cover a finite abelian group**

[Read the note (3 pages)](Last-Five-Groups.pdf) · [Editable source](last-five-groups.typ) · [По-русски](RU.md)

Take a set A in a finite abelian group G and add up the elements of every subset. If A is large enough, the sums give the whole group. How do the largest sets look for which something is missing? For groups of odd order n with smallest prime divisor p and composite n/p it was known that they follow one simple pattern (Gao, Hamidoune, Lladó and Serra, 2003; B. Bajnok, *Additive Combinatorics: A Menu of Research Problems*, 2018, [arXiv:1705.07444](https://arxiv.org/abs/1705.07444)) except for the two groups of order 45 and the three groups of order 125. The note closes these five cases. One failure of the general pattern was known before, in the cyclic group of order 27; the note lists all sets of this kind.

## Results

1. **Problem E.110.** In a group of order 45 a set of 16 elements misses something if and only if it is a subgroup of order 15 with one more element.
2. **Problem E.112.** In a group of order 125 a set of 28 elements misses something if and only if it is a subgroup of order 25 with three more elements from two opposite cosets.
3. **The only exception is the cyclic group of order 27.** There the sets of 10 elements that miss something are the subgroup of order 9 with one more element and the 18 sets u·{0, ±1, ±2, ±3, ±4, 5} with u prime to 3. One of these sets was known.

The proof uses a lemma of Olson (1975) and a short computer search. We make no claim of priority. This is an AI-assisted research note from the BIOS × Delirium Research Lab. It has not been reviewed by an outside mathematician.

## Reproduction

Python 3.9 or newer is enough. No external packages.

    python3 verify_packet.py

This checks the file hashes and runs `check/five.py` (about half a minute): the two finite lemmas of the proof and the complete list for the groups of order 27. The optional program `check/asymmetric.cpp` proves the key step a second time by a search through all sets, without Olson's lemma:

    c++ -std=c++17 -O3 -o asymmetric check/asymmetric.cpp && ./asymmetric 45 && ./asymmetric 125

Code is under the MIT License, text under CC BY 4.0.
