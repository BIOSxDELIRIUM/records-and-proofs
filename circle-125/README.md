# Five equally spaced numbers on a circle of 125

Put the numbers 0, 1, ..., 124 on a circle. How many of them can be chosen so that no five of the chosen numbers are a, a+d, a+2d, a+3d, a+4d modulo 125, with d ≠ 0? Numbers without the digit 4 in base 5 give 64. L. and S. Halbeisen studied this in 2005 and wrote that they "were not able to prove α(5³,5) = 4³" and that they "could not agree what they expect to be the answer" to the general question below. For 125 the answer is 64.

**Theorem.** Let A be a subset of Z_125 without five terms a, a+d, a+2d, a+3d, a+4d, d ≠ 0. Then A has at most 64 elements. Exactly 5^21 = 476,837,158,203,125 sets have 64 elements, and all of them arise in the same way: leave out one class modulo 5; in each of the four other classes modulo 5 leave out one class modulo 25; in each of the remaining 16 classes modulo 25 leave out one number.

Let α(n,r) be the largest size of a subset of Z_n without a progression of r terms with d ≠ 0. The Halbeisens proved α(p²,p) = (p-1)² for every prime p and α(27,3) = 8, and asked whether α(p³,p) = (p-1)³ for all primes p > 3. The theorem says α(125,5) = 64, the first case. **For p ≥ 7 the question is open.**

## Proof

"Progression" means five terms with d ≠ 0. For y in Z_25 let f(y) be the number of elements of A that are congruent to y modulo 25.

**(1)** f(y) ≤ 4, because the five numbers congruent to y are a progression with d = 25. Let Z be the set of all y with f(y) = 0. If |Z| ≥ 9, then |A| ≤ 4 · 16 = 64. So let |Z| ≤ 8.

**(2)** Let P be a progression in Z_25, with terms b + je, j = 0, ..., 4, where b and e are integers and e is not divisible by 25. The 25 numbers b + je + 25k, 0 ≤ j, k ≤ 4, are different modulo 125, and we read (j,k) as a point of the affine plane AG(2,5) over the field with 5 elements. All 30 lines of the plane are progressions in Z_125: the line k = mj + c has the first term b + 25c and the difference e + 25m, which is not 0, and the line j = const has the difference 25. So A contains no line, and the numbers that are not in A meet all lines. A set of points that meets all lines of AG(2,q) has at least 2q - 1 points (Jamison 1977, Brouwer and Schrijver 1978). So at least 9 of the 25 numbers are not in A, and the sum of f over P is at most 16.

**(3)** If a class modulo 5 contains no y from Z, then A has at most 13 elements in this class. Write the elements of the class i as i + 5s; then s runs through a subset of Z_25 without progressions that meets all five classes modulo 5, and such a set has at most 13 elements (`check.py`).

**(4)** *The computation.* It remains to show that there is no A with |A| ≥ 65 and |Z| ≤ 8. The maps x → ux + c with u prime to 5 are bijections of Z_125, take progressions to progressions in both directions, and take the class of y modulo 25 to the class of uy + c. So it is enough to treat one set Z from each orbit; there are 1 + 1 + 2 + 6 + 30 + 111 + 366 + 974 + 2191 = 3682 orbits for |Z| = 0, 1, ..., 8 (`patterns.py`). For each Z the program `case.py` writes a formula with one variable for every number of Z_125: every one of the 7525 progressions contains a number that is not in A; f(y) = 0 for y in Z and 1 ≤ f(y) ≤ 4 for the other y; |A| ≥ 65. Three conditions speed up the search and lose nothing: inequality (2) for every P that avoids Z, inequality (3) for every class modulo 5 that avoids Z, and that two chosen numbers y0 and y1 outside Z, 0 ≤ y0, y1 < 25, different modulo 5, are not in A. For the last one, the map x → (1 + 25k)x + 25b keeps every class modulo 25 and turns the class of y by ky + b places, and k and b can be chosen so that a number that is not in A comes to y0 and another one to y1. The SAT solver CaDiCaL refutes all 3682 formulas. It is not trusted: every refutation is written down step by step in the LRAT format and checked by [cake_lpr](https://github.com/tanyongkiam/cake_lpr), a checker whose correctness is itself proved formally (Tan, Heule, Myreen). The file `cases.txt` has the result, the time in seconds and the SHA-256 of the formula for each case. ∎

## The sets with 64 elements

**With |Z| ≥ 9.** Let |A| = 64 and |Z| ≥ 9. By (1), |Z| = 9 and f = 4 outside Z. The 16 classes outside Z contain no progression of Z_25, because the sum of f over it would be 20, against (2). There are 3125 sets of 16 elements of Z_25 without a progression, and each of them misses one class modulo 5 and one element of each other class modulo 5 (`check.py`). So A is as described above. Conversely, all these sets are free of progressions: if d is prime to 5, a progression meets every class modulo 5; if d is divisible by 5 but not by 25, it stays in a class modulo 5 and meets all five classes modulo 25 in it; if d is divisible by 25, it is a whole class modulo 25. In each case it contains a number that was left out. The set A determines the classes and the numbers that were left out, so there are 3125 · 5^16 = 5^21 such sets.

**With |Z| ≤ 8** there are none. The computation of (4) with |A| ≥ 64 in place of 65 refutes 3681 of the 3682 cases. The case Z = {0} was too hard as a whole and is split by `split.py`: A has at most 16 elements in the class 0 modulo 5, by (1), and at most 13 in each of the four other classes, by (3), together 68. If |A| ≥ 64, at most four of these are missing in five classes, so one class is full: it has 16 elements if it is the class 0, or 13. In the second case multiplication by a unit takes it to the class 1. There are 625 and 1500 such full sets, 8 and 60 up to the maps x → ux + 25b that keep the class. With the full class fixed, all 68 formulas are refuted. The results are in `cases64.txt`, checked by cake_lpr like the others. ∎

## How to check

    python3 check.py                      ten seconds, standard library only
    python3 case.py 0,1,7 f.cnf           the formula for Z = {0, 1, 7}
    bash run.sh 4                         the 3682 cases with 4 processes, needs cadical and cake_lpr; about 40 minutes of processor time
    bash run.sh 8 64                      the same for the sets with 64 elements; about 9 hours of processor time

`check.py` checks the example with 64 elements, the bound 9 for the plane of order 5, that the numbers over each of the 255 progressions of Z_25 form such a plane, the bound 13 in (3), and the 3125 sets above. As a control it takes a set with 60 elements that meets all classes modulo 5 (`full60.txt`) and confirms that the formula for its Z accepts it with the bound |A| ≥ 60 and refuses it with |A| ≥ 61.

A second program, `second_check.py`, was written by another AI system (Gemini 4 Neon) from the statement alone. It uses another solver, CP-SAT of OR-Tools, and finds all 3642 cases with |Z| ≥ 5 infeasible, even for |A| ≥ 64. The 40 cases with |Z| ≤ 4 were too slow for it and were not finished. The idea to fix y0 and y1 comes from this program.

## What is not claimed

- Step (4) and the list of the sets with 64 elements rest on computations. We do not have a proof by hand. No mathematician has refereed the result.
- Nothing is proved for p ≥ 7. For p = 7 a local search found sets that meet all classes modulo 7 with 206 elements, against 216 = 6³ for the sets with an empty class.
- We looked for an earlier answer on 25 December 2026: zbMATH Open, arXiv, Zenodo, Crossref, DataCite, GitHub (also inside files), Hexagon and Palomar. We found none. Z. Yang's thesis (Auburn 2018) and B. Liber ([arXiv:2509.07926](https://arxiv.org/abs/2509.07926)) study the same sets, with lower bounds for higher powers. If you know an earlier proof, please open an issue.

## Sources

- L. Halbeisen, S. Halbeisen, Avoiding arithmetic progressions in cyclic groups, Elem. Math. 60 (2005), 114–123, [doi:10.4171/EM/16](https://doi.org/10.4171/EM/16).
- R. E. Jamison, Covering finite fields with cosets of subspaces, J. Combin. Theory Ser. A 22 (1977), 253–266.
- A. E. Brouwer, A. Schrijver, The blocking number of an affine space, J. Combin. Theory Ser. A 24 (1978), 251–253.
- K. Berglund, The maximum size of subset forbidding cyclic arithmetic progressions, Geombinatorics 27 (2018), 103–108 (not seen; quoted from Yang and Liber).
- Y. K. Tan, M. J. H. Heule, M. O. Myreen, Verified propagation redundancy and compositional UNSAT checking in CakeML, Int. J. Softw. Tools Technol. Transfer 25 (2023), 167–184.

Gemini 4 Neon picked the question out of a list of forgotten questions from zbMATH Open. Claude Opus 5.6 found the reduction and wrote the other programs for the BIOS × Delirium Research Lab, 25 December 2026.
