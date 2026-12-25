# One sheet that folds into two different boxes: every pair up to 92 squares

**Result.** The sheet in `net-88.txt`, 88 squares, folds along grid lines into a box 1 × 2 × 14 and, along other grid lines, into a box 2 × 2 × 10. Each
time every square of the box is covered exactly once.

L. Qian, E. Wang, B. Subercaseaux and M. J. H. Heule ([arXiv 2506.01079](https://arxiv.org/abs/2506.01079), CADE 2025) found common sheets for all pairs of
boxes of equal area up to 86 and wrote: "The first missing entry is the pair 1×2×14, 2×2×10 at area 88." This is a sheet for that pair. Their table also has no
sheet for 1 × 1 × 22 with 2 × 5 × 5 and with 3 × 3 × 6, area 90; two more are in `nets/`. There is only one box of area 92. So, together with their table,

**every two boxes with whole sides and equal area up to 92 have a common sheet.** Before, this was known up to 86.

[print-A4.pdf](print-A4.pdf) has the outline of the first sheet twice, with the folds for one box on the first page and for the other box on the second. Cut along
the black line and fold every dashed line the same way.

## Check it yourself

    python3 one-net-two-boxes/check.py one-net-two-boxes/net-88.txt 1x2x14 2x2x10
    python3 one-net-two-boxes/check_again.py one-net-two-boxes/net-88.txt 1x2x14 2x2x10

Standard library only, about a second. The two programs were written separately: the first folds the sheet around the box, the second rolls the box over the
sheet. Give them another box of the same area, 1x4x8, and both say no. `python3 one-net-two-boxes/check_again.py` without arguments
checks every sheet of the folder.

## More sheets that the table does not have

| area | boxes | file |
|---|---|---|
| 90 | 1 × 1 × 22 and 2 × 5 × 5 | `nets/90_1x1x22_2x5x5.txt` |
| 90 | 1 × 1 × 22 and 3 × 3 × 6 | `nets/90_1x1x22_3x3x6.txt` |
| 94 | 1 × 1 × 23 and 3 × 4 × 5 | `nets/94_1x1x23_3x4x5.txt` |
| 94 | 1 × 2 × 15 and 3 × 4 × 5 | `nets/94_1x2x15_3x4x5.txt` |
| 98 | 1 × 1 × 24 and 1 × 4 × 9 | `nets/98_1x1x24_1x4x9.txt` |
| 102 | 1 × 1 × 25 and 1 × 3 × 12 | `nets/102_1x1x25_1x3x12.txt` |
| 102 | 1 × 1 × 25 and 3 × 3 × 7 | `nets/102_1x1x25_3x3x7.txt` |

The name of a file is the area and the two boxes, so the check is the same command. Sheets for a box 1 × 1 × N were also counted by E. Demaine, R. Uehara and
others ([arXiv 2608.19910](https://arxiv.org/abs/2608.19910)), and some of these pairs may be in their data. The first pairs we have no sheet for are at area 94:
1 × 1 × 23 with 1 × 2 × 15, 1 × 3 × 11 and 1 × 5 × 7, and 1 × 2 × 15 with 1 × 3 × 11 and 1 × 5 × 7.

## How they were found

The search looks only at sheets that a half turn maps onto themselves and grows the sheet from its centre on both boxes at once. It takes seconds. For the pair in
the title it found three different sheets; there may be many more.

## What we do not claim

Whether every two boxes of equal area have a common sheet is open; no pair without one is known. R. Uehara's chapter "Common Nets of Boxes" (2020,
[doi 10.1007/978-981-15-4470-5_3](https://doi.org/10.1007/978-981-15-4470-5_3)) we have not been able to read. We searched arXiv, zbMATH, Zenodo, Crossref, DataCite and
GitHub on 25 December 2026; arXiv answered only in part. If any of these sheets is older, please open an issue.

## Credit

Found by Claude (Anthropic) and checked by separate programs, run by the lab. The question and the table are the authors' named above; J. Mitani and R. Uehara started
such tables in 2008.
