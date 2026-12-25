# (12,4,63) is tight: 63 four-dimensional subspaces of R^12 on the simplex bound

**Theorem.** There are 63 subspaces of dimension 4 of R^12 with all squared chordal distances equal to 84/31, the
simplex bound n(m-n)/m * N/(N-1) of Conway, Hardin and Sloane (1996). So the packing is optimal.

[Henry Cohn's table](https://cohn.mit.edu/grassmannian) marked this row "unclear whether bound is tight" on
24 December 2026 (listed distance 2.7096773995, bound 2.7096774194).

## Check it yourself

    python3 tight63/verify63.py tight63/cert63.json

Standard library only, a few seconds, integers and fractions. The last line is THEOREM VERIFIED.
[12-4-63.txt](12-4-63.txt) (decimal approximations) holds the coordinates in the layout of the table.

## Construction

A group of order 27 (Z9 semidirect Z3) acts on R^12, realised over the rationals inside Q(z)^2 with z a ninth root of
unity. The 63 subspaces are two orbits of 27 and one orbit of 9. The equations are 72 pair conditions and 3 tight-frame
conditions; their Jacobian has full rank at the point of the certificate, and a Newton-Kantorovich argument in exact
rational arithmetic gives an exact solution next to it. The argument and the model are described at the top of
`verify63.py`.

## Better packings for four other rows marked "unclear"

| row (m,n,N) | table on 24 December 2026 | [here](better) | simplex bound | what is left |
|---|---|---|---|---|
| (7,2,18) | 1.5126049647 | 1.5126049947 | 1.5126050421 | 4.7e-8 |
| (12,2,35) | 1.7156862730 | 1.7156862744 | 1.7156862746 | 4.8e-11 |
| (14,2,43) | 1.7551020334 | 1.7551020408 | 1.7551020409 | 8.7e-13 |
| (15,2,46) | 1.7718518264 | 1.7718518518 | 1.7718518519 | 1.2e-12 |

These are **not** exact solutions and they do not show that the bound is attained, although the last two agree with it to about
ten printed digits. Since 25 December 2026 [notbound](../notbound) proves that there is no exact solution near them. For (7,2,18) there is now a
better packing, [1.5126050419](../notbound/packing-7-2-18.txt), 1.1e-10 below the bound, and it is a near miss too. The files hold the coordinates in the layout of the table. To recompute the distances at 50 digits:

    cd tight63/better
    python3 check_distances.py 7-2-18.txt:7:2:18 12-2-35.txt:12:2:35 14-2-43.txt:14:2:43 15-2-46.txt:15:2:46

## What was known

- The table listed a packing by D. Bentley ([data set](https://doi.org/10.5281/zenodo.25521509)) at 2.7096773995, about 2·10⁻⁸ below the bound. The solution here was found by our own search over group orbits, from random starting points.
- Existence proofs of this kind are an established method (Cohn, Kumar and Minton, 2016, and others).
- A search of Zenodo on 24 December 2026 showed no earlier proof for this row. This is not a proof that there is none; if you
  know one, please open an issue.

## Credit

Found and proved by Claude (Anthropic), run by the lab. Not refereed.
