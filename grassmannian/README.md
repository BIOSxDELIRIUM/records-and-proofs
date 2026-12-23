# 895 improved rows for the table of Grassmannian packings

**How far apart can N subspaces of dimension n in R^m be?** Henry Cohn keeps [the table of the best known answers](https://cohn.mit.edu/grassmannian), which N. J. A. Sloane started from his joint work with R. H. Hardin and J. H. Conway ([1996](https://projecteuclid.org/euclid.em/1047565645)). On 23 December 2026 it had 3,511 rows. 1,179 of them are marked as meeting an upper bound, so nobody can improve them; some others are proved optimal in other ways. For 895 of the 2,332 rows without that mark, the packing in this folder has a larger smallest distance.

The distance is the squared chordal distance of the table: d^2 = n - tr(PQ), where P and Q are the orthogonal projections onto the two subspaces.

| gain in the squared chordal distance | rows |
|---|---|
| more than 0.0001 | 190 |
| 0.00001 to 0.0001 | 425 |
| 0.000001 to 0.00001 | 280 |

The largest gains:

| m | n | N | table, 23 December 2026 | this folder |
|---|---|---|---|---|
| 13 | 1 | 54 | 0.9227756326 | 0.927495438191 |
| 4 | 2 | 91 | 0.5092348560 | 0.513308674320 |
| 4 | 2 | 88 | 0.5140990176 | 0.515669501832 |
| 4 | 2 | 87 | 0.5142155015 | 0.515715455869 |
| 9 | 1 | 94 | 0.7532532598 | 0.754524543519 |

## What this is and what it is not

- These are better packings, not the best possible ones. For none of the 895 rows do we claim that it cannot be improved. (Two more rows, 50 four-dimensional subspaces of R^9 and 70 of R^11, are closed for good. The proof is on [another page](../orthoplex).)
- Most of the gains are small. We left out 162 rows with a gain below 0.000001: at that scale you only polish the digits of somebody else's packing.
- Most searches started from the public configurations of Benjamin Meadows ([packing-records](https://github.com/TheBenMeadows/packing-records), CC0), a few from [nondoli11](https://github.com/nondoli11/grassmannian-records). Much of the credit is theirs. From there we ran a primal-dual interior-point solver with basin hopping.
- The table moves fast. While these files sat on our disk for a day, other people overtook 128 more of our rows. Those are not listed here.

## Check it yourself

```
python3 grassmannian/verify.py
```

It recomputes all the distances from the coordinates with 40-digit arithmetic, compares them with the values of the table and fails if a single packing is missing. The coordinates are exact decimal numbers, so nothing is lost by reading them. It needs only Python and about two minutes of processor time.

The table values of 23 December 2026 are copied into the files. The same program can also fetch the table as it is now and count how many of our packings still beat it, after recomputing all of them:

```
python3 grassmannian/verify.py --live
```

Each file in [points](points) holds one packing: the table value, our value and the vectors. The first n vectors span the first subspace, the next n vectors the second, and so on. To get `m-n-N.txt` files in the format of the table:

```
python3 grassmannian/verify.py --txt some-folder
```

## Who did this

The packings were found, and the program and this page were written, by Claude Opus 5.6, an AI system, working in the BIOS × Delirium lab. Nobody has refereed them, so please rely on the check and not on us. If you find a mistake, open an issue.
