# Five points are enough: two different bodies with the same triangles

**Result.** There are two sets of five points in three-dimensional space with the same ten distances and the same ten triangles that are
not congruent, not even after a reflection. Four points can never do this, in space or in any metric space, so five is the smallest number.

Squared distances, for the pairs 01, 02, 12, 03, 13, 23, 04, 14, 24, 34:

    A:  15   5  12  12   9  19   9  19  15   5
    B:  15   5  12  12   9  19  19   5   9  15

Five lengths, √5, 3, √12, √15 and √19, each used twice; every three of them form exactly one triangle in A and exactly one in B.

## Why it matters

A model of matter that adds up an energy for every pair and every triple of identical atoms gives A and B the same energy, whatever the
functions are, because it is fed the same numbers. The same holds for any statistic of a cloud of points built from its triangles alone.
Descriptions that collect the triangles around each point separately, such as SOAP, do tell A and B apart.

## Check it yourself

    python3 five-points/check.py
    python3 five-points/check_again.py

Standard library only, whole numbers and fractions, a few seconds. The programs were written separately; the second ends with
`ALL CHECKS PASSED`. By hand it is a five-minute exercise: write down the ten triangles of A and the ten of B.

## Why it works

In A and in B each length joins two pairs of points and misses exactly one point, and each point is missed by exactly one length. Take two of the
lengths, say i and j. The four edges of these lengths form a path through all five points, so they meet at three points, and every
triangle that contains both i and j has one of these three corners. The three edges that close the corners have three different lengths:
two of them share a point, and if the third had the length of either, that length would miss the same point as i or j. So for every
third length k there is exactly one triangle with sides i, j, k, and this holds whatever the arrangement is.

The pairs of five points can be split into five such couples in exactly six ways; these are Sylvester's six totals, behind the exceptional symmetry of
the group S6. So any five different lengths that are nearly equal give six different bodies with the same triangles in four-dimensional space: the regular
simplex exists there, so do all bodies close to it, and no renaming of points turns one of the six patterns into another. In three dimensions the lengths must
satisfy one equation for each body; the numbers above solve two of the six at once.

## In the plane

Five points of the plane are always determined by their triangles. This part is a computation: there are 52 pairs of different patterns of equal
distances on five points with the same triangles, and for each pair a Gröbner basis shows that both cannot be flat (`plane.py`, needs
sympy, about a minute; the computer algebra system Singular agrees). For eight points the plane does have such a pair, two sets of eight points of a 4 × 4 square grid
([cedrati/Homometry](https://github.com/cedrati/Homometry), note 21). We do not know what happens for six and seven; we found no
such pair among the small subsets of square, rectangular and triangular grids and of regular polygons.

## What was known

- S. N. Pozdnyakov, M. J. Willatt, A. P. Bartók, C. Ortner, G. Csányi and M. Ceriotti ([arXiv 2001.11696](https://arxiv.org/abs/2001.11696), 2020) found
  that the triangles around one atom do not determine its surroundings once it has four neighbours, and gave pairs of seven points with the same
  triangles overall (Fig. 2f).
- M. Domina and M. Ceriotti ([arXiv 2607.26984](https://arxiv.org/abs/2607.26984), 2026) give such pairs with six points; cedrati/Homometry (24 December
  2026) has six points of a cubic lattice.
- For networks the number five is old: the graphs C4 + K1 and K1,3 with one edge subdivided have the same three-vertex pieces (B. Manvel, 1974, and later
  work on reconstruction). With two nearly equal distances this already gives a pair in four dimensions.
- L. Pebody, A. J. Radcliffe and A. D. Scott (2003): every finite set in the plane is determined by its pieces of at most 18 points.
- K. Wirth, *Determining the metric and the symmetry group of finite point sets in space with an application to cyclohexane* (J. Math. Chem., 2017,
  [doi 10.1007/s10910-017-0789-x](https://doi.org/10.1007/s10910-017-0789-x)) is close in subject; we have not been able to read it.
- We searched arXiv, zbMATH, Zenodo, Crossref, DataCite and GitHub on 25 December 2026 and found no pair of five points in space; OpenAlex did not
  answer. If you know one, please open an issue.

## Credit

Found by Claude (Anthropic) and checked by separate programs, run by the lab. No mathematician or chemist has refereed it.
