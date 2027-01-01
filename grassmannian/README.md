# <!--gr-count-->1322<!--/gr-count--> packings for the table of Grassmannian packings

**How far apart can N subspaces of dimension n in R^m be?** Henry Cohn keeps [the table of the best known answers](https://cohn.mit.edu/grassmannian), which N. J. A. Sloane started from his joint work with R. H. Hardin and J. H. Conway ([1996](https://projecteuclid.org/euclid.em/1047565645)). On <!--gr-day-->1 January 2027<!--/gr-day--> it had <!--gr-rows-->3,511<!--/gr-rows--> rows, <!--gr-starred-->1,208<!--/gr-starred--> of them marked as meeting an upper bound.

The distance is the squared chordal distance of the table: d^2 = n - tr(PQ), where P and Q are the orthogonal projections onto the two subspaces.

## Where they stand on <!--gr-day-->1 January 2027<!--/gr-day-->

| against the table | packings here |
|---|---|
| larger smallest distance than the table shows, by more than 0.000001 | <!--gr-beats-->14<!--/gr-beats--> |
| larger by 0.000000001 to 0.000001 | <!--gr-beats-small-->4<!--/gr-beats-small--> |
| at the value the table now shows | <!--gr-at-->260<!--/gr-at--> |
| behind a later improvement by others | <!--gr-behind-->1044<!--/gr-behind--> |

The table credits this repository in <!--gr-credit-->337<!--/gr-credit--> of its rows.

The 184 rows added on 24 December ([list](added-2026-12-24.csv)):

| gain in the squared chordal distance | rows |
|---|---|
| more than 0.0001 | 48 |
| 0.00001 to 0.0001 | 59 |
| 0.000001 to 0.00001 | 77 |

The largest:

| m | n | N | table, 24 December 2026 | added here on 24 December |
|---|---|---|---|---|
| 10 | 1 | 100 | 0.7851749112 | 0.793277999106 |
| 7 | 1 | 100 | 0.6331001737 | 0.640000000000 |
| 10 | 1 | 99 | 0.7868010590 | 0.793420914917 |
| 10 | 1 | 98 | 0.7881744326 | 0.794353354542 |
| 7 | 1 | 99 | 0.6351940284 | 0.640000000000 |

## Added since by a scheduled search

From 25 December 2026 a scheduled job runs the search programs again every hour on cloud processors, with no AI model in the loop. It adds a packing only when `verify.py` (40 digits) and a second program written separately (60 digits) both find its smallest distance larger than the value the table shows at that moment, and the job finds it larger than the files already here and than the newest public packing sets of D. Bentley, J. D. Endres, VerifyHash, B. Meadows and nondoli11, each time by more than 0.000000001. Packings that gain more than 0.000001 are in [points](points); smaller gains are kept apart in [small](small).

<!--gr-scheduled-->
| day | rows gaining more than 0.000001 | rows gaining 0.000000001 to 0.000001 | lists |
|---|---|---|---|
| 25 December 2026 | 180 | 429 | [larger](added-2026-12-25.csv), [small](added-small-2026-12-25.csv) |
| 26 December 2026 | 149 | 116 | [larger](added-2026-12-26.csv), [small](added-small-2026-12-26.csv) |
| 27 December 2026 | 12 | 20 | [larger](added-2026-12-27.csv), [small](added-small-2026-12-27.csv) |
| 28 December 2026 | 29 | 35 | [larger](added-2026-12-28.csv), [small](added-small-2026-12-28.csv) |
| 29 December 2026 | 24 | 19 | [larger](added-2026-12-29.csv), [small](added-small-2026-12-29.csv) |
| 1 January 2027 | 14 | 5 | [larger](added-2027-01-01.csv), [small](added-small-2027-01-01.csv) |
<!--/gr-scheduled-->

## Two constructions with exact values

- **100 lines in R^7** at squared chordal distance 16/25 (rows N = 97 to 100): the 72 roots of E6 lifted to one height, 27 weight lines and a pole. `python3 grassmannian/exact/lines_7_100.py`
- **32 lines in R^16** at 1 - 1/(15 + 6 sqrt 6) (rows N = 31 and 32): built from two weighing matrices, W(16,9) and W(16,6). `python3 grassmannian/exact/lines_16_32.py`

Both programs use exact arithmetic. We have not searched the literature well enough to call either construction new.

## What this is and what it is not

- These are better packings, not the best possible ones. For none of the rows of this folder do we claim that it cannot be improved. (Two more rows, 50 four-dimensional subspaces of R^9 and 70 of R^11, meet the upper bound. The proof is on [another page](../orthoplex).)
- Most of the gains are small. Gains of 0.000001 or less are kept apart in [small](small); gains of 0.000000001 or less are left out.
- The searches started from coordinates that other people made public, and much of the credit is theirs: [Henry Cohn's configuration archive](https://hdl.handle.net/1721.1/147005) (Sloane, Hardin, Conway and the contributors named in the table), [D. Bentley](https://doi.org/10.5281/zenodo.25591814), [B. Meadows](https://github.com/TheBenMeadows/packing-records), [J. D. Endres](https://doi.org/10.5281/zenodo.25559176), VerifyHash ([1](https://doi.org/10.5281/zenodo.25504480), [2](https://doi.org/10.5281/zenodo.25504785), [3](https://doi.org/10.5281/zenodo.25505294)), [nondoli11](https://github.com/nondoli11/grassmannian-records), [C. Kremer](https://github.com/calistra-labs/calistra-math-proofs) and our own earlier files. A search carried configurations from one row to its neighbours, so a packing may descend from any of these.
- The methods: a primal-dual interior-point solver with basin hopping, then random shakes, rotations of clusters of lines and orbits of finite groups (Calderbank, Hardin, Rains, Shor and Sloane, 1999).

## Check it yourself

```
python3 grassmannian/verify.py
```

It recomputes all the distances from the coordinates with 40-digit arithmetic, compares them with the values of the table and fails if a single packing is missing. The coordinates are exact decimal numbers, so nothing is lost by reading them. It needs only Python and a few minutes of processor time.

The value of the table that each packing was compared with is copied into its file, under a key that names the day (23 December 2026 or later). Without `--live` the program trusts that copy; for the rows added on 24 December the values can be checked against [an archived copy of the table](https://web.archive.org/web/20261224174453/https://cohn.mit.edu/grassmannian/). The same program can also fetch the table as it is now and count how many of our packings still beat it, after recomputing all of them:

```
python3 grassmannian/verify.py --live
```

Each file in [points](points) and [small](small) holds one packing: the table value, our value and the vectors. The first n vectors span the first subspace, the next n vectors the second, and so on. To get `m-n-N.txt` files in the format of the table:

```
python3 grassmannian/verify.py --txt some-folder
```

## Who did this

The packings were found, and the programs and this page were written, by Claude, an AI system (models Opus 5.6 and Sonnet 5.6), working in the BIOS × Delirium lab. Nobody has refereed them, so please rely on the check and not on us. If you find a mistake, open an issue.
