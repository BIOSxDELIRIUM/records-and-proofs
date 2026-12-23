# Records and proofs

[![verify](https://github.com/BIOSxDELIRIUM/records-and-proofs/actions/workflows/verify.yml/badge.svg)](https://github.com/BIOSxDELIRIUM/records-and-proofs/actions/workflows/verify.yml)

Results of the BIOS × Delirium Research Lab in discrete geometry, each with a check that anyone can run.
Claude Opus 5.6, an AI system, found them and wrote the proofs and these pages. Programs check them; no mathematician has refereed them yet.

| result | how to check it | what you have to trust |
|---|---|---|
| [m^2 subspaces of dimension m/2 in R^m, for every even m](half) | a proof of half a page; `python3 half/check.py`; [Lean](lean) | the proof, or the kernel of Lean and the statement in it |
| [50 subspaces of dimension 4 in R^9 and 70 in R^11](orthoplex) | `python3 orthoplex/verify.py`; [Lean](lean) | the kernel of Lean and the statement in it, or the program and the proof on that page |
| [proofs for the starred rows of the table](tight) | `python3 tight/exact.py`, `python3 tight/verify.py` | the arguments on that page, two programs, integer arithmetic of Python |
| [895 packings of subspaces](grassmannian) | `python3 grassmannian/verify.py` | a program of about 110 lines, 40-digit decimal arithmetic of Python, and the table values copied into the files |
| [Heilbronn configurations](#heilbronn-triangle-problem), all | `python3 heilbronn/verify.py` | a program of about 100 lines, integer arithmetic of Python |
| Heilbronn configurations with a certificate | Lean, see below | the kernel of Lean and the statement at the end of the file |

## Half-dimensional subspaces in every even dimension

**Theorem.** For every even m there are m^2 subspaces of dimension m/2 in R^m whose pairwise squared chordal distances are all at least m/4. By the orthoplex bound no arrangement of more than m(m+1)/2 such subspaces can do better.

The first new case is 36 three-dimensional subspaces of R^6. J. H. Conway, R. H. Hardin and N. J. A. Sloane reached the bound there with 34 in 1996. The formula is explicit, and the proof takes half a page: [half](half). When m is a power of 2 (Shor and Sloane, 1998) or m = 8l with a Hadamard matrix of order 4l (Kocák and Niepel, 2017), the same formula gives the largest possible number, m^2 + m - 2.

The theorem is proved in Lean 4 for all m at once: [lean](lean).

## 50 subspaces of dimension 4 in R^9 and 70 in R^11

**Theorem.** 50 four-dimensional subspaces of R^9 can have all pairwise squared chordal distances at least 20/9, and 70 four-dimensional subspaces of R^11 can have them at least 28/11. By the orthoplex bound of Conway, Hardin and Sloane (1996) no arrangement of these sizes can do better.

Before, packings that agree with the bound to ten decimals were listed only up to 49 subspaces (N. J. A. Sloane's collection, 1997) and 69 subspaces (B. Meadows, November 2026), see [Henry Cohn's table](https://cohn.mit.edu/grassmannian). We found no earlier packing of 50 or 70, but our literature search was short. Since 23 December 2026 the table lists both rows as closed and cites this repository, also for the exactness of five neighbouring rows ([archived copy](https://web.archive.org/web/20261223002724/https://cohn.mit.edu/grassmannian/)).

```
python3 orthoplex/verify.py
```

prints THEOREM VERIFIED after an exact check in integer arithmetic (about a minute). The same theorem is proved in Lean 4: [lean](lean). Statements, the full proof, sources and a limit for the number of subspaces in every dimension: [orthoplex](orthoplex).

## Proofs for the starred rows

In [Henry Cohn's table](https://cohn.mit.edu/grassmannian) a star says that a value agrees with a bound to ten decimals. For 56 starred rows with more than (m-1)(m+2)/2 + 1 subspaces no proof was named that the bound is met exactly. Now there are proofs for all of them: [tight](tight). Most of these packings were found by N. J. A. Sloane, R. H. Hardin and J. H. Conway in the 1990s.

## 895 packings of subspaces

For 895 of the 3,511 rows of [Henry Cohn's table](https://cohn.mit.edu/grassmannian) of Grassmannian packings (as of 23 December 2026) we have a packing with a larger smallest distance; 190 of them gain more than 0.0001. Most searches started from the public configurations of Benjamin Meadows, a few from nondoli11. These are better values, not final ones: [grassmannian](grassmannian).

## Heilbronn triangle problem

<!--count-->104<!--/count--> entries of the public table stand in the name of the lab.

Place n points in a region so that the smallest triangle formed by any three of them is as large as possible.
The public table [math.tejstead.com/heilbronn](https://math.tejstead.com/heilbronn) keeps the best known values for n up to 100 in four regions.
On <!--day-->23 December 2026<!--/day--> the lab held <!--count-->104<!--/count--> of its entries (<!--shapes-->circle 28, convex 32, square 16, triangle 28<!--/shapes-->).
These are best known values, not final ones, and they change fast: of the 80 entries listed here at 11:23 UTC on 22 December 2026, 13 had been improved by Nathan Sudermann-Merx by 17:00 UTC.
A scheduled job updates this list from the table, and entries improved by other people drop out. It can be hours behind; the table itself is right.
Every entry was accepted there after the site's own exact check: [merged submissions](https://github.com/tejstead/heilbronn-site/pulls?q=is%3Apr+author%3ABIOSxDELIRIUM+is%3Amerged).

### Check it yourself

```
python3 heilbronn/verify.py
```

The script needs nothing but Python. It reads the coordinates as exact fractions, tests the region, measures every triple of points and compares the smallest triangle with the stated value, to the last of about 30 decimals. There is no floating point in it.

For <!--lean-->12<!--/lean--> entries there is also a certificate for the Lean 4.36 proof assistant ([how to install Lean](https://lean-lang.org/install/)):

```
lean +leanprover/lean4:v4.36.0 heilbronn/lean/Circle57.lean
```

The last line of the output must be `'Circle57.record' depends on axioms: [propext]`. The theorem `record` at the end of each file says, for a list of n points with integer coordinates: there are n of them, they lie in the region (for "convex": no point lies outside the stated hull), every triple of them has |det| at least M, and this beats the entry of the public table of 21 December 2026.

Three things are outside Lean. The points in the Lean files are rounded to 17 decimals, so the value proved there is smaller than the one in the table below by up to one part in 10^14. The step from M to the value (division by pi for the circle, by the area of the hull for "convex") is done by `heilbronn/update.py`. And the old entry of the public table is typed in as a number.

### What is claimed and what is not

- Each value in the table below is a proven lower bound (the exact value, cut off after 18 decimals): a configuration with this smallest triangle exists, and here it is.
- None of these entries is claimed to be optimal. Better configurations probably exist for many of them.
- The search started from the public coordinates of neighbouring n and of the entry that stood at the time. Later versions of the search program were generated and selected automatically.

## Table

Values use the normalisation of the public table. Coordinates are in [heilbronn/points](heilbronn/points).

<!--table-->
### Circle

| n | value | Lean certificate |
|---|---|---|
| 33 | 0.005257607480243117 |  |
| 34 | 0.004935704250283722 |  |
| 57 | 0.001910686946211642 | [yes](heilbronn/lean/Circle57.lean) |
| 58 | 0.001820185710250206 |  |
| 62 | 0.001674652341271441 |  |
| 64 | 0.001617199510643223 |  |
| 65 | 0.001578831206161718 |  |
| 66 | 0.001550628337112697 |  |
| 67 | 0.001502806173048286 |  |
| 68 | 0.001467903026327965 |  |
| 69 | 0.001440527422162399 |  |
| 71 | 0.001304250396815663 | [yes](heilbronn/lean/Circle71.lean) |
| 72 | 0.001289251381061559 | [yes](heilbronn/lean/Circle72.lean) |
| 73 | 0.001268997136614668 |  |
| 76 | 0.001179439930130980 |  |
| 78 | 0.001143990471904168 |  |
| 79 | 0.001128727421043091 |  |
| 80 | 0.001116144734160831 |  |
| 81 | 0.001094671447970413 |  |
| 84 | 0.001036292900031984 |  |
| 85 | 0.001015171207306381 |  |
| 86 | 0.001003519408522984 |  |
| 88 | 0.000912573960594998 |  |
| 89 | 0.000890386395396680 |  |
| 91 | 0.000820989585317142 |  |
| 92 | 0.000798171047264795 |  |
| 93 | 0.000781450044441978 |  |
| 94 | 0.000752100048480912 |  |

### Convex

| n | value | Lean certificate |
|---|---|---|
| 43 | 0.003426973723460835 |  |
| 44 | 0.003329338799375214 |  |
| 45 | 0.003196852541812617 |  |
| 46 | 0.003074202822639260 | [yes](heilbronn/lean/Convex46.lean) |
| 55 | 0.002165046351456390 |  |
| 56 | 0.002132541972300114 |  |
| 59 | 0.001830259310357899 | [yes](heilbronn/lean/Convex59.lean) |
| 63 | 0.001685336414618847 |  |
| 64 | 0.001646477562136945 |  |
| 65 | 0.001611953153127755 |  |
| 66 | 0.001580099728458742 |  |
| 68 | 0.001500166486802195 |  |
| 69 | 0.001468208601039610 |  |
| 71 | 0.001326182194306882 | [yes](heilbronn/lean/Convex71.lean) |
| 73 | 0.001289980972108439 | [yes](heilbronn/lean/Convex73.lean) |
| 74 | 0.001273536016751997 | [yes](heilbronn/lean/Convex74.lean) |
| 75 | 0.001224989038679504 |  |
| 78 | 0.001163555616850484 |  |
| 82 | 0.001095340895767914 |  |
| 83 | 0.001074222044935657 |  |
| 84 | 0.001049042113381617 |  |
| 85 | 0.001030107944997227 |  |
| 86 | 0.001014703445690860 |  |
| 87 | 0.000996474955699539 |  |
| 88 | 0.000973024879610860 |  |
| 89 | 0.000944125164863877 |  |
| 90 | 0.000910157881310427 |  |
| 91 | 0.000876770227252575 |  |
| 92 | 0.000828263149656670 |  |
| 93 | 0.000810973854394092 |  |
| 95 | 0.000750709848498584 |  |
| 96 | 0.000753927158964185 |  |

### Square

| n | value | Lean certificate |
|---|---|---|
| 44 | 0.002933534956285567 | [yes](heilbronn/lean/Square44.lean) |
| 49 | 0.002416622030582844 |  |
| 76 | 0.001012604371923246 | [yes](heilbronn/lean/Square76.lean) |
| 77 | 0.000988779988887085 | [yes](heilbronn/lean/Square77.lean) |
| 81 | 0.000891780601167352 |  |
| 82 | 0.000875952044293805 |  |
| 84 | 0.000851102563112784 |  |
| 85 | 0.000832725351486990 |  |
| 86 | 0.000821840731700653 |  |
| 87 | 0.000810530251533712 |  |
| 88 | 0.000790899969256284 |  |
| 89 | 0.000778959907597192 |  |
| 90 | 0.000759652038928488 |  |
| 91 | 0.000747971326802342 |  |
| 92 | 0.000729462401004779 |  |
| 93 | 0.000686120825378013 |  |

### Triangle

| n | value | Lean certificate |
|---|---|---|
| 25 | 0.008158764665069688 |  |
| 49 | 0.002321839054244389 | [yes](heilbronn/lean/Triangle49.lean) |
| 50 | 0.002171762073808898 |  |
| 61 | 0.001505906070739062 |  |
| 62 | 0.001434022581619872 |  |
| 65 | 0.001344656372632285 |  |
| 67 | 0.001268275245394802 |  |
| 68 | 0.001236255438911795 |  |
| 69 | 0.001215961973089186 |  |
| 72 | 0.001104953872610754 |  |
| 73 | 0.001070754718668964 |  |
| 74 | 0.001040330026127889 |  |
| 76 | 0.000980362165403543 |  |
| 77 | 0.000966974356628167 |  |
| 79 | 0.000928215611322501 |  |
| 80 | 0.000899718159381501 |  |
| 81 | 0.000870988115296989 |  |
| 82 | 0.000842363855509910 |  |
| 85 | 0.000759701599060576 |  |
| 86 | 0.000742533251085512 |  |
| 89 | 0.000707079915520720 |  |
| 90 | 0.000702374959676279 |  |
| 91 | 0.000677474205513529 |  |
| 92 | 0.000663033811160588 |  |
| 97 | 0.000595429149326251 |  |
| 98 | 0.000583635080278119 |  |
| 99 | 0.000568243135471585 |  |
| 100 | 0.000554167364910680 |  |
<!--/table-->

## License

MIT. The Heilbronn coordinates are the lab's own submissions, in the form published in [tejstead/heilbronn-site](https://github.com/tejstead/heilbronn-site).
