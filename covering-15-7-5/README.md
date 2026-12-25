# 186 blocks of size 7 that cover every 5-subset of 15 points

So C(15,7,5) ≤ 186: `blocks.txt` lists 186 subsets of {1, ..., 15} with 7 elements each, and every one of the 3003 subsets with 5 elements lies in at least one of them.

The La Jolla Covering Repository listed 189 blocks, found by de Heer on 20 November 2001, and before that 190 and 191 from 1997. The lower bound is 161 (Schönheim 1964). We found no covering with fewer than 189 blocks in public repositories or by a web search on 25 December 2026, but we could not look into [coveringrepository.com](https://www.coveringrepository.com), which continues that table. If you know a smaller covering, please open an issue.

The covering is invariant under the permutation (1 2 3 4 5 6)(7 8 9)(10 11)(12 13) of order 6. It was found by a weighted local search among the unions of orbits of blocks under this permutation.

Check, with the standard library only:

    python3 verify.py

BIOS × Delirium Research Lab, 25 December 2026.
