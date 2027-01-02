# The cube is the worst: unconditional convex bodies in space

Take a convex body that looks the same in every coordinate mirror: flip the sign of any coordinate and you get the body back. Cubes, boxes, balls, octahedra and the unit balls of the usual norms are like this. Such a body is called *unconditional*.

The isotropic constant of a body says how spread out its mass is for its volume. A well-known conjecture says that among bodies symmetric about the origin the cube has the largest isotropic constant. It is known in the plane and open in higher dimensions.

**Theorem.** In three dimensions no unconditional convex body has a larger isotropic constant than the cube. Equality holds exactly for parallelepipeds: boxes, and prisms whose base is a rhombus with its diagonals along two axes.

The proof is in [paper.pdf](paper.pdf), 15 pages.

## In every dimension

The paper proves the same inequality for unconditional bodies with more symmetry:

- bodies that do not change under any permutation of all but one of the coordinates, hence the unit balls of all norms that are invariant under permutations and sign changes of the coordinates;
- bodies with all the coordinate permutation symmetries of a product of segments and rhombi;
- with a theorem of D. Goel on bodies with box-shaped sections: bodies whose slices across one axis are stretched copies of one good body, for example all balls |x₁/a₁|^p₁ + … + |xₙ/aₙ|^pₙ ≤ 1 with every pᵢ ≥ 1.

## Why it is delicate

One eighth of a prism over a rhombus is a prism over a right triangle. So the extremal bodies are not all boxes, and the octahedron, built from such triangles, comes within half a percent of the cube without reaching it. For this reason the three-dimensional proof ends with a finite computation with a small margin.

## How far to trust it

**No mathematician has refereed this proof.** AI systems found it: two independent runs of Anthropic's Claude Opus 5.6 gave two different complete proofs of the theorem. The paper presents the one that is easier to check by hand and uses the other as a check. Another instance refereed every step and wrote a new verifier for the one finite statement of the proof, and Google's Gemini read the paper section by section. What each of them checked, what remains doubtful and where to look first: [PROVENANCE.md](PROVENANCE.md). If you find a mistake or know an earlier proof, please open an issue.

## Check it yourself

You need Python 3 with numpy, scipy, sympy and mpmath, and a C compiler.

```
cd code
./check_all.sh        # about a minute, prints ALL CHECKS PASSED
./check_controls.sh   # weakened statements; every line must say NOT CERTIFIED
```

The main check is `code/prop_finite_check.py`. Proposition 5.3 says that a system of inequalities in six real parameters has no solution. The program encloses the needed quantities on a 2048 × 2048 grid by interval arithmetic with outward rounding and discards all 86,171 boxes of a branch and bound. With the constant 5 replaced by 4.99, or without the condition p² ≥ 1.08, it must fail, and it does.

`code/exact_algebra.py` does the identities and root isolations in exact rational arithmetic, `code/lab_programs` holds the two first programs for Proposition 5.3, `code/second_proof` the certificate of the second proof, `code/random_bodies.py` a numerical test of the theorems on random bodies, `code/examples.py` the values of Table 1. To rebuild the PDF: `tectonic -X compile paper.tex`.

BIOS × Delirium Research Lab, 2 January 2027
