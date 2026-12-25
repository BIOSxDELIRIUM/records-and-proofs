# 186 blocks of size 7 that cover every 5-subset of 15 points

So C(15,7,5) ≤ 186: `blocks.txt` lists 186 subsets of {1, ..., 15} with 7 elements each, and every one of the 3003 subsets with 5 elements lies in at least one of them.

The size is not new. The [Covering Repository](https://www.coveringrepository.com), which continues the La Jolla table, already had 186 on 24 October 2026: the value stands in the copy of its table that Wynand van Staden used for a [random sample](https://github.com/WynandVStaden/covering-design-records/blob/46e52ddaf4738ef34fbf82df3f2b49447fcd2132/baselines/random_sample/order_plain.tsv) (row `15 7 5 5 186`; the date is in the [protocol](https://github.com/WynandVStaden/covering-design-records/blob/46e52ddaf4738ef34fbf82df3f2b49447fcd2132/baselines/random_sample/PROTOCOL.md)). On the morning of 25 December 2026 this page compared only with the frozen La Jolla table, which lists 189 (de Heer, 20 November 2001), and we announced 186 as an improvement. That was our mistake.

The covering here comes from our own search, and anyone can read and check it; we do not know whether it is isomorphic to the one listed there. The lower bound is 161 (Schönheim 1964). If you know a smaller covering, please open an issue.

The covering is invariant under the permutation (1 2 3 4 5 6)(7 8 9)(10 11)(12 13) of order 6. It was found by a weighted local search among the unions of orbits of blocks under this permutation.

Check, with the standard library only:

    python3 verify.py

BIOS × Delirium Research Lab, 25 December 2026.
