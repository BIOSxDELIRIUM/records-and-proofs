# Records and proofs

[![verify](https://github.com/BIOSxDELIRIUM/records-and-proofs/actions/workflows/verify.yml/badge.svg)](https://github.com/BIOSxDELIRIUM/records-and-proofs/actions/workflows/verify.yml)

World records of the BIOS × Delirium Research Lab, each with a check that anyone can run.
Found and verified by the lab with Claude Opus 5.6.

## Two solved packing problems

**Theorem.** 50 four-dimensional subspaces of R^9 can have all pairwise squared chordal distances at least 20/9, and 70 four-dimensional subspaces of R^11 can have them at least 28/11. No arrangement is better, so these cases are closed: unlike a record, the answer cannot be beaten. Before, this was known only up to 49 and 69 subspaces.

```
python3 orthoplex/verify.py
```

prints THEOREM VERIFIED after an exact check in integer arithmetic (about a minute). Statements, proof and an upper bound for all dimensions: [orthoplex](orthoplex).

## Heilbronn triangle problem: <!--count-->80<!--/count--> standing records

Place n points in a region so that the smallest triangle formed by any three of them is as large as possible.
The public table [math.tejstead.com/heilbronn](https://math.tejstead.com/heilbronn) keeps the best known values for n up to 100 in four regions.
On <!--day-->22 December 2026<!--/day--> the lab held <!--count-->80<!--/count--> of its entries (<!--shapes-->circle 15, convex 23, square 6, triangle 36<!--/shapes-->).
This page follows that table: GitHub refreshes it every day, records improved by other people drop out.
Every entry was accepted there after the site's own exact check: [merged submissions](https://github.com/tejstead/heilbronn-site/pulls?q=is%3Apr+author%3ABIOSxDELIRIUM+is%3Amerged).

### Check it yourself

```
python3 heilbronn/verify.py
```

The script needs nothing but Python. It reads the coordinates as exact fractions, tests the region, measures every triple of points and compares the smallest triangle with the stated value.

For <!--lean-->35<!--/lean--> entries there is also a certificate for the Lean 4.36 proof assistant. Its kernel checks every triple; the only axiom used is `propext`:

```
lean heilbronn/lean/Circle57.lean
```

### What is claimed and what is not

- Each value is a proven lower bound: a configuration with this smallest triangle exists, and here it is.
- None of these entries is claimed to be optimal. A better configuration may exist: at least one entry set by the lab that week was improved by someone else within hours.
- The search started from the public coordinates of neighbouring n and of the entry that stood at the time. The later versions of the search program were written by an automated evolution loop.

## Table

Values use the normalisation of the public table. Coordinates are in [heilbronn/points](heilbronn/points).

<!--table-->
### Circle

| n | value | Lean certificate |
|---|---|---|
| 55 | 0.002038830040189570 | [yes](heilbronn/lean/Circle55.lean) |
| 57 | 0.001910686946211642 | [yes](heilbronn/lean/Circle57.lean) |
| 58 | 0.001820185710250206 |  |
| 67 | 0.001382170207071840 | [yes](heilbronn/lean/Circle67.lean) |
| 68 | 0.001363989744713026 | [yes](heilbronn/lean/Circle68.lean) |
| 69 | 0.001340295909245924 | [yes](heilbronn/lean/Circle69.lean) |
| 71 | 0.001304250396815663 | [yes](heilbronn/lean/Circle71.lean) |
| 72 | 0.001289251381061559 | [yes](heilbronn/lean/Circle72.lean) |
| 73 | 0.001268918765727560 | [yes](heilbronn/lean/Circle73.lean) |
| 76 | 0.001116229869374960 | [yes](heilbronn/lean/Circle76.lean) |
| 91 | 0.000806108921661618 |  |
| 92 | 0.000783796412533850 |  |
| 93 | 0.000773079208988974 |  |
| 94 | 0.000752100048480912 |  |
| 95 | 0.000719282635790230 |  |

### Convex

| n | value | Lean certificate |
|---|---|---|
| 43 | 0.003408877383982628 |  |
| 44 | 0.003315432267827005 |  |
| 45 | 0.003196852541812617 |  |
| 46 | 0.003074202822639260 | [yes](heilbronn/lean/Convex46.lean) |
| 59 | 0.001830259310357899 | [yes](heilbronn/lean/Convex59.lean) |
| 61 | 0.001692837787728100 | [yes](heilbronn/lean/Convex61.lean) |
| 70 | 0.001342575787208952 | [yes](heilbronn/lean/Convex70.lean) |
| 71 | 0.001326182194306882 | [yes](heilbronn/lean/Convex71.lean) |
| 73 | 0.001289980972108439 | [yes](heilbronn/lean/Convex73.lean) |
| 74 | 0.001273536016751997 | [yes](heilbronn/lean/Convex74.lean) |
| 75 | 0.001220800606112480 | [yes](heilbronn/lean/Convex75.lean) |
| 76 | 0.001175808327442393 | [yes](heilbronn/lean/Convex76.lean) |
| 77 | 0.001135521280455518 | [yes](heilbronn/lean/Convex77.lean) |
| 79 | 0.001091518713033517 | [yes](heilbronn/lean/Convex79.lean) |
| 82 | 0.000987780830102509 |  |
| 85 | 0.000930012962395952 |  |
| 91 | 0.000836372465449223 |  |
| 92 | 0.000813256924386043 |  |
| 93 | 0.000801500158508243 |  |
| 94 | 0.000776180544596885 |  |
| 95 | 0.000746413003091717 |  |
| 96 | 0.000725600584505346 |  |
| 97 | 0.000709971102917481 |  |

### Square

| n | value | Lean certificate |
|---|---|---|
| 44 | 0.002933534956285567 | [yes](heilbronn/lean/Square44.lean) |
| 49 | 0.002416622030582844 |  |
| 76 | 0.001012604371923246 | [yes](heilbronn/lean/Square76.lean) |
| 77 | 0.000988779988887085 | [yes](heilbronn/lean/Square77.lean) |
| 82 | 0.000872065257397297 |  |
| 93 | 0.000686120825378013 |  |

### Triangle

| n | value | Lean certificate |
|---|---|---|
| 100 | 0.000554167364910680 |  |
| 49 | 0.002321839054244389 | [yes](heilbronn/lean/Triangle49.lean) |
| 50 | 0.002171762073808898 |  |
| 51 | 0.002117240648497354 | [yes](heilbronn/lean/Triangle51.lean) |
| 53 | 0.001966442455259933 |  |
| 54 | 0.001876588981619568 |  |
| 55 | 0.001785735317741272 | [yes](heilbronn/lean/Triangle55.lean) |
| 56 | 0.001744171941612756 |  |
| 57 | 0.001710113271880454 |  |
| 60 | 0.001489052455718717 | [yes](heilbronn/lean/Triangle60.lean) |
| 61 | 0.001437694146769494 |  |
| 62 | 0.001403751364122984 | [yes](heilbronn/lean/Triangle62.lean) |
| 68 | 0.001186527462920236 | [yes](heilbronn/lean/Triangle68.lean) |
| 69 | 0.001166499897173052 | [yes](heilbronn/lean/Triangle69.lean) |
| 75 | 0.000991023224258428 | [yes](heilbronn/lean/Triangle75.lean) |
| 76 | 0.000958938176849177 | [yes](heilbronn/lean/Triangle76.lean) |
| 77 | 0.000933746595673229 | [yes](heilbronn/lean/Triangle77.lean) |
| 78 | 0.000926750160661754 | [yes](heilbronn/lean/Triangle78.lean) |
| 79 | 0.000890101570910805 | [yes](heilbronn/lean/Triangle79.lean) |
| 80 | 0.000858562346937869 |  |
| 81 | 0.000837114481562473 |  |
| 82 | 0.000814186764538749 |  |
| 83 | 0.000795876062072313 |  |
| 87 | 0.000719980992188285 |  |
| 88 | 0.000711723328848888 |  |
| 89 | 0.000698711777064915 |  |
| 90 | 0.000685403826649370 |  |
| 91 | 0.000676966188657116 |  |
| 92 | 0.000663033811160588 |  |
| 93 | 0.000644120642119028 |  |
| 94 | 0.000632985730993059 |  |
| 95 | 0.000619973914865509 |  |
| 96 | 0.000606179735182139 |  |
| 97 | 0.000592737738967947 |  |
| 98 | 0.000582311343167031 |  |
| 99 | 0.000568243135471585 |  |
<!--/table-->

## License

MIT. The coordinates are the ones published in [tejstead/heilbronn-site](https://github.com/tejstead/heilbronn-site) (MIT).
