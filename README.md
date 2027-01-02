# Records and proofs

Cite: E. Fadeev and BIOS × Delirium Research Lab, Records and proofs, [doi:10.5281/zenodo.25614707](https://doi.org/10.5281/zenodo.25614707) (this DOI always leads to the newest version).

[![verify](https://github.com/BIOSxDELIRIUM/records-and-proofs/actions/workflows/verify.yml/badge.svg)](https://github.com/BIOSxDELIRIUM/records-and-proofs/actions/workflows/verify.yml)

## Start here: five results

Each has a short paper and something you can run, a Lean proof or a program. No human referee has read these papers yet, so a careful look at any one of them is the best help we can get. If you find a mistake or want to ask something, please [open an issue](https://github.com/BIOSxDELIRIUM/records-and-proofs/issues).

1. **The sixth problem of Busemann and Petty (1956).** In a convex body that is symmetric about the origin, take a central section as the base of a cone and put its apex in the body. In which body does the largest such cone fill the smallest share of the volume? In ellipsoids, and only in them, in every dimension from 3 to 13 and in every sufficiently high dimension. Dimensions 12 and 13 and the high ones are new to our knowledge. [Paper on high dimensions](busemann-petty/all-bodies/paper.pdf) · [dimensions up to 13](busemann-petty/up-to-13)
2. **Kaplan's conjecture on the card game SET (2012).** More properties on the cards never give more SETs. In other words, among n points of a space over the field with three elements the largest number of lines does not depend on the dimension, once there is room for n points. [Five pages](kaplan-set-conjecture/More-Properties-Never-Give-More-SETs.pdf) · [with a Lean proof](kaplan-set-conjecture)
3. **A question of Harborth and Mengersen (1996) on Ramsey numbers.** Their lower bound q² + q + 2 for R(C₄, K_{m,n}), where n = q² − (m−1)q + (m−1)(m−2)/2 + 1, is the exact value for every m ≥ 2 and every prime power q ≥ 200m³; for m = 4 every prime power q ≥ 3 will do. [Paper and Lean proof](ramsey-c4-k3n)
4. **Every Hadamard matrix gives an optimal packing of subspaces.** A Hadamard matrix of order m gives (m−1)(m+2) subspaces of dimension m/2 in Rᵐ on the orthoplex bound of Conway, Hardin and Sloane, for example 154 subspaces of dimension 6 in R¹². New to our knowledge for m = 12, 20, 28 and so on. [Ten pages](hadamard-packings/hadamard_packings.pdf) · [with a Lean proof](hadamard-packings)
5. **The cube is the worst.** Among bodies symmetric about the origin the cube should have the largest isotropic constant: its mass should be the most spread out for its volume. We prove this in space for every convex body with the three mirror symmetries of a box, and in every dimension for the unit balls of all norms that do not change when the coordinates are permuted or change sign. [Paper](unconditional-slicing/paper.pdf) · [its checks](unconditional-slicing). In the plane we prove the stronger form for entropy, a conjecture of Fradelizi and Marín Sola (2024): among even log-concave densities with a given covariance matrix the uniform density on a parallelogram has the least entropy. [Paper](planar-slicing-entropy/paper.pdf) · [three checks of its certificate](planar-slicing-entropy)

The complete list, with the way to check each entry, follows.

## All results

Results of the BIOS × Delirium Research Lab in combinatorics, discrete and convex geometry, each with a check that anyone can run.
AI systems run by the lab, mainly Claude Opus 5.6, developed the proofs and wrote these pages. Some entries formalize earlier results. GPT-6.3-astra found the largest families for Hadamard matrices, the 39 and 42 planes and the lab's proofs for the sixth problem of Busemann and Petty in every sufficiently high dimension and in dimensions 3 to 13, of which only 12 and 13 are new to our knowledge. Claude checked them again. Gemini 4 found four of the eight 2-factorizations, the construction of distance integral graphs, the Lean proofs for integral graphs and for Hendry's conjecture, the whist tournaments, the three numbers of one-factorizations and the three graphs that are not critical. Programs check the results, with two exceptions: that a Hadamard matrix of any order m is enough is proved in the text, and the program checks single orders; the papers on the problems of Busemann and Petty are written proofs, and their programs only test constants and look for counterexamples, except in dimensions 3 to 13, where a program checks the certificates that the proof uses. No mathematician has refereed it yet.

| result | how to check it | what you have to trust |
|---|---|---|
| [What arithmetic can exclude for distance-regular graphs: an exact procedure decides, for every association scheme with integral eigenvalues, whether its identities and parities have a solution on some unimodular lattice. On the 445 arrays with integral eigenvalues in the tables of Brouwer, Cohen and Neumaier (diameters 3 and 4) exactly 12 have none, and each of them was already known not to exist, so these arguments give no new exclusion there; for {27,16,9;1,3,12} the arithmetic reason is new](drg-arithmetic-exact) | the proof, [four pages](drg-arithmetic-exact/DRG-Arithmetic.pdf); `python3 drg-arithmetic-exact/verify_packet.py` checks all 433 certificates twice, once with a checker written by another model family (one minute) | the written proof, checked by a second AI model family; no human reviewer yet |
| [The cube is the worst, in space: no convex body in R³ that is symmetric in the three coordinate planes has a larger isotropic constant than the cube, and equality holds exactly for parallelepipeds. In every dimension the same holds for the unit balls of all norms invariant under permutations and sign changes of the coordinates, and for all balls Σ\|xᵢ/aᵢ\|^pᵢ ≤ 1. New to our knowledge; for all symmetric bodies, and for unconditional bodies from dimension 4 on, the question stays open](unconditional-slicing) | the proof, [fifteen pages](unconditional-slicing/paper.pdf); `unconditional-slicing/code/check_all.sh` checks the finite part in a minute, and `check_controls.sh` shows that the check can fail | the written proof, and for dimension three one program of about 260 lines in interval arithmetic; the balls with different exponents use a preprint of D. Goel; checked section by section by a second AI model family; no human reviewer yet |
| [Antipodal covers of complete graphs and sums of two squares: for which parameters (n, r, c) that pass the integrality conditions do the identities and parities of such a cover have a solution on some unimodular lattice? For all, except when a − b and a second number are sums of two coprime squares and one of four simple congruences holds, where a and b are the integral eigenvalues; then there is no cover. This contains the 101 exclusions of Plummer and Kovaľ with n ≤ 1300 and the four known infinite families, for every n at once. The other covers stay undecided. The closed form and the converse are new to our knowledge](antipodal-covers-two-squares) | the proof, [five pages](antipodal-covers-two-squares/Two-Squares-Covers.pdf); `python3 antipodal-covers-two-squares/verify_packet.py` builds the lattices for all 5938 parameter sets in exact arithmetic (two minutes) | the written proof, checked by a second AI model family; no human reviewer yet |
| [Gluing two bodies never makes the isotropic constant worse: for symmetric convex bodies and every p from 1 to ∞, L(K₁ ⊕ₚ K₂)^(a+b) ≤ L(K₁)^a · L(K₂)^b, with equality only in the trivial cases. So the conjecture that the cube has the largest isotropic constant is preserved under ℓp-sums, and holds for Hanner polytopes, mixed-norm balls and everything built so from segments and planar bodies](lp-sums-isotropic-constant) | the proof, [three pages](lp-sums-isotropic-constant/paper.pdf) | your own reading; checked by a second AI model family, no human reviewer yet |
| [More properties never give more SETs: Kaplan's conjecture of 2012 is true for every number of cards. Among n points of a space over F_3 the largest number of lines is the same in every dimension with room for n points, and every best set lies in the smallest one. With the largest number of SETs for each n up to the full deck of 81 cards](kaplan-set-conjecture) | the proof, [five pages](kaplan-set-conjecture/More-Properties-Never-Give-More-SETs.pdf); Lean 4.36.0 + Mathlib on `lean/SetMaximum.lean`; `python3 kaplan-set-conjecture/verify_packet.py` for the deck | the kernel of Lean, checked again by `nanoda` (19,981 declarations), and two short definitions; for 48 to 60 cards about 90 lines of C++ |
| [Prime symmetries that arithmetic cannot exclude: an automorphism of prime order of the missing Moore graph of degree 57 can only have order 3, 5, 7, 11, 13 or 19. For each of them there is a unimodular lattice of rank 3250 with the identity and both parity conditions of the adjacency matrix and with such a symmetry (for the order 5 without fixed points). So these lattice axioms alone rule out none of the six. For strongly regular graphs in general the criterion of Djematene and Kovaľ is necessary and sufficient for a lattice with a free symmetry, under bounds on the dimensions. The graph itself stays open](moore57-prime-symmetries) | the proof, [five pages](moore57-prime-symmetries/Prime-Symmetries.pdf); `python3 moore57-prime-symmetries/verify_packet.py` builds the local lattices in exact arithmetic (40 seconds) | the written proof, checked by a second AI model family with its own program; no human reviewer yet |
| [Open strongly regular graphs that cannot be vertex-transitive: for 32 open parameter sets of Brouwer’s table no graph is vertex-transitive, for 66 none is a Cayley graph. The criterion is due to Djematene and Kovaľ; the closed form, the consequence for transitivity and the list are ours](srg-not-vertex-transitive) | the proof, [four pages](srg-not-vertex-transitive/Reciprocity-SRG.pdf); `python3 srg-not-vertex-transitive/verify_packet.py` tests the condition on real graphs with real automorphisms and recomputes the list | the written proof, checked by a second AI model family with its own program; no human reviewer yet |
| [Conference graphs and sums of two squares: the classical condition is exact. A conference graph on v vertices requires that v is a sum of two squares. We show that this is also sufficient for a unimodular lattice of rank v with the identity and both parities of the adjacency matrix (v ≥ 13 not a square). With the note on the exact reach, every open entry of Brouwer’s table has such a lattice. Whether the open graphs exist is not decided](conference-graphs-exact-condition) | the proof, [three pages](conference-graphs-exact-condition/Conference-Exact.pdf); `python3 conference-graphs-exact-condition/verify_packet.py` checks the determinant and the product formula and compares with real Paley graphs | the written proof, checked by a second AI model family with its own program; no human reviewer yet |
| [The exact reach of arithmetic conditions for strongly regular graphs: when do the identities and parities of a strongly regular graph have a solution on some unimodular lattice? Exactly when one congruence modulo 4 holds, or when −1 is not a square modulo the difference of the eigenvalues (for multiplicities at least 6 and at least 17 vertices). In Brouwer’s table it fails for 77 pairs, all known not to exist; all 1221 open pairs with integral eigenvalues have such a lattice, and so has the missing Moore graph. The necessity was known, the converse is new to our knowledge](srg-arithmetic-exact-reach) | the proof, [five pages](srg-arithmetic-exact-reach/Exact-Reach-SRG.pdf); `python3 srg-arithmetic-exact-reach/verify_packet.py` builds the local lattices for all open pairs in exact arithmetic (one minute) | the written proof, checked by a second AI model family with its own program; the status of the rows in Brouwer’s table; no human reviewer yet |
| [Unitary Moore graphs: the matrix equation of the missing Moore graph of degree 57 has solutions in unitary matrices, and so does every degree q² + q + 1. The Petersen graph and the Hoffman–Singleton graph are the first two members of this family. A tripling step leads from degree 7 to degree 57, and for degree 21, where no such graph exists, there is a 63 × 63 solution of zeros and sixth roots of unity. Whether the graph of degree 57 exists stays open](unitary-moore-graphs) | the proof, [four pages](unitary-moore-graphs/Unitary-Moore-Graphs.pdf); `python3 unitary-moore-graphs/verify_packet.py` checks the formulas and the examples in exact arithmetic | the written proof, checked by a second AI model family with its own program; no human reviewer yet |
| [A subgroup and one more point: how few sums can three or more distinct elements of a set have? For m ≥ h + 4 elements of an abelian group and h ≥ 3, the sums of h different elements fill a coset or there are at least 2m − 2 of them (2m − 3 for h = 3); the only exception is m = 8, h = 4. This generalizes Lev’s conjecture from two to more summands, as asked in Problem D.94 of Bajnok’s problem book](restricted-sums-one-more-point) | the proof, [nine pages](restricted-sums-one-more-point/One-More-Point.pdf); `python3 restricted-sums-one-more-point/verify_packet.py` runs the finite part of the proof (eight pairs m, h in groups of order up to 32) and tests the lemmas on all sets in small groups | your own reading of the proof, which uses Kneser’s theorem |
| [Every Hadamard matrix gives an optimal Grassmannian packing: (m − 1)(m + 2) subspaces of dimension m/2 in R^m on the orthoplex bound of Conway, Hardin and Sloane (1996), for every m that is the order of a Hadamard matrix. Known for powers of two and multiples of eight; new to our knowledge for m = 12, 20, 28 and so on. With a partial converse](hadamard-packings) | the paper, [ten pages](hadamard-packings/hadamard_packings.pdf); `python3 hadamard-packings/check/check2_order_m.py`; the construction in [Lean](lean/OrthoplexPackings/Hadamard.lean) | for the construction, the kernel of Lean and the statement in it; for the upper bound and the converse, your own reading |
| [Even log-concave laws in the plane: for a given covariance matrix the uniform law on a centred parallelogram, and only it, has the least entropy. This is the planar case of the entropy form of the sharp symmetric slicing conjecture (Fradelizi and Marín Sola, 2024), with an explicit remainder](planar-slicing-entropy) | the proof, [ten pages](planar-slicing-entropy/paper.pdf); `python3 planar-slicing-entropy/verify.py` and two more programs check the finite part | the programs for the finite part, your own reading for the rest; GPT-6.3 found the proof, Claude refereed and wrote it, no person has refereed it; no Lean |
| [One in h: the largest set of residues modulo n in which no h elements, repetition allowed, add up to zero. This proves a conjecture from Bajnok’s problem book (F.5) for all n and h, and gives an upper bound for every finite abelian group and every target. The bound is exact in many cases; up to order 200 there are six exceptions, with exact values](h-fold-sums-missing-element) | the proof, [five pages](h-fold-sums-missing-element/One-in-h.pdf); `python3 h-fold-sums-missing-element/verify_packet.py` compares both theorems with an exhaustive search in small groups; the conjecture and the general bound also in Lean 4, [one file](h-fold-sums-missing-element/lean/OneInH.lean), with a proof of Kneser’s theorem | Lean for the conjecture and the bound, your own reading for the exactness in noncyclic groups |
| [Four out of fourteen: any fourteen residues modulo 17 contain four whose sixteen subset sums are all different. This refutes a conjecture from Bajnok’s problem book (F.190). Also the exact threshold for the moduli 2ᵏ + 1 and 2ᵏ + 3, and the answers to two more problems of the book, F.158 and F.161](signed-sums-distinct-residues) | the proof, [four pages](signed-sums-distinct-residues/Four-out-of-Fourteen.pdf); `python3 signed-sums-distinct-residues/verify_packet.py` checks all subsets for n ≤ 19 and runs the finite part of the proof | your own reading of an elementary proof |
| [The last five groups: which sets do not cover a finite abelian group by their subset sums? The structure theorem of Gao, Hamidoune, Lladó and Serra (2003) left five groups open, two of order 45 and three of order 125. They follow the general pattern; the only exception is the cyclic group of order 27, with the full list of its exceptional sets](subset-sums-last-five-groups) | the proof, [three pages](subset-sums-last-five-groups/Last-Five-Groups.pdf); `python3 subset-sums-last-five-groups/verify_packet.py` does the finite part in half a minute | your own reading of a short proof, which uses a lemma of Olson |
| [Three rooks on a triangle: how many rooks attack all cells of a triangular board with n + 1 cells on a side? At least 0.4387n − 3/7 and at most 11n/24 + 2. A conjecture of 2022 on the exact number is false; the small counterexamples go back to Wagon and Pratt (2013)](rooks-triangular-board) | the proof, [five pages](rooks-triangular-board/Three-Rooks-on-a-Triangle.pdf); the lower bound also in Lean 4, [one file](rooks-triangular-board/lean/RookBoard.lean); `python3 rooks-triangular-board/verify_packet.py` | your own reading of the upper bound, Lean for the lower one |
| [Greedy and slow: recolouring the most unhappy vertex of a two-coloured graph can take far more than O(n) steps. This answers Problem 19.5 of the British Combinatorial Conference (Cowen). The general bound follows from a theorem of Papp and Wattenhofer (2019); new is a simple example where every run has exactly 2k³ + 4k² − 2 steps on 18k² − 4 vertices](greedy-two-colouring-slow) | the proof, [three pages](greedy-two-colouring-slow/Greedy-and-Slow.pdf); `python3 greedy-two-colouring-slow/verify_packet.py` runs the algorithm with several rules for ties | your own reading of an elementary proof, and the cited theorem for the general bound |
| [Diamonds and squares: thirteen problems from Bajnok's book of research problems on two or three elements of a finite abelian group. Among them: all groups of rank two in which every element is a short signed sum of two fixed elements, all groups in which the largest set without short relations has one element, and a proof of Day's conjecture on triples with a better bound](two-generators-abelian-groups) | the proof, [seven pages](two-generators-abelian-groups/Diamonds-and-Squares.pdf); `python3 two-generators-abelian-groups/verify_packet.py` compares all theorems with the definitions in small ranges | your own reading of an elementary proof; for two of the results, cited theorems |
| [Thirty-nine instead of forty: Bajnok's conjecture on the smallest number of sums of three distinct elements in cyclic groups (Conjecture D.56) is false. Sixteen residues modulo 410 have 39 sums, and for two infinite families the exact minimum and all extremal sets are determined](three-distinct-elements-cyclic) | the counterexample can be checked by hand; the proof, [three pages](three-distinct-elements-cyclic/Thirty-Nine-Instead-of-Forty.pdf); `python3 three-distinct-elements-cyclic/verify_packet.py` | Kneser's theorem, a short program for 1,422 partitions, and your own reading of the proof |
| [Covers that cannot exist: a bound for antipodal distance-regular covers of complete graphs, a² + (c − 1)² ≤ 2(c − 1)(n − 1), and a stronger one for c = 2. They exclude 47 parameter sets with n ≤ 1300, 46 of which are out of reach of the classical theorems on large cliques, and limit spreads in strongly regular graphs with the parameters of generalized quadrangles](antipodal-covers-bound) | the proof, [six pages](antipodal-covers-bound/Covers-That-Cannot-Exist.pdf); `python3 antipodal-covers-bound/verify_packet.py` checks all 47 parameter sets in exact arithmetic | your own reading of the proof, which uses only eigenvalues and counting |
| [An extra property costs a card: n cards that use more independent properties than necessary contain at most as many SETs as the best n − 1 cards. The same holds for quads in the game EvenQuads, which was a conjecture of Byrapuram et al. (2023), and the best EvenQuads hands are unique up to symmetry](extra-property-set-quads) | the proof, [four pages](extra-property-set-quads/An-Extra-Property-Costs-a-Card.pdf); Lean 4.36.0 + Mathlib on `lean/Quads.lean` and `lean/SharpLoss.lean`; `python3 extra-property-set-quads/verify_packet.py` for small cases | the kernel of Lean, checked again by `nanoda` (19,786 and 20,149 declarations), and a few short definitions |
| [No small group can build the missing Moore graph: at every vertex of a Moore graph of degree 57 the matchings between the branches generate the alternating or the symmetric group of degree 56, and so do the matchings between any 54 of the 57 branches](moore57-matching-group) | the proof, [seven pages](moore57-matching-group/Matchings-in-a-Moore-Graph-of-Degree-57.pdf); `python3 moore57-matching-group/verify_packet.py`, with `--full` for the complete search by two programs (about 1.5 hours of processor time); Lean 4.36.0 + Mathlib on `lean/Primitive.lean` | the list of the nine primitive groups of degree 56, your own reading of a short proof and two independent search programs in C++ of about 200 and 300 lines; the kernel of Lean and `nanoda` (17,914 declarations) for the step that makes the group primitive |
| [Eight instead of nine: Matzke's conjecture on signed sums in cyclic groups (Conjecture D.38 in Bajnok's book of research problems, 2013) is false. Modulo 22 the residues 0, 1, 11, 21 have eight sums of at most two signed terms, and the smallest number of sums is determined for all cyclic groups](signed-sumsets-cyclic) | the proof, [two pages](signed-sumsets-cyclic/Eight-Instead-of-Nine.pdf); `python3 signed-sumsets-cyclic/verify_packet.py` compares the formula with complete enumerations | Kneser's theorem and your own reading of a short proof; the counterexample can be checked by hand |
| [The runner-up to the star: among all trees with n ≥ 5 vertices the second smallest distance-unbalancedness belongs to exactly one tree, two equal stars joined at their centres. This was conjectured by Miklavič and Šparl in 2020](distance-unbalancedness-trees) | the proof, [three pages](distance-unbalancedness-trees/The-Runner-Up-to-the-Star.pdf); `python3 distance-unbalancedness-trees/verify_packet.py` checks all trees with at most 16 vertices | your own reading of an elementary proof |
| [Two conjectures of Smith and Montemanni (2026) on the missing Moore graph of degree 57 are false: partial graphs with 30 of the 57 branches from the plane over F_29, and with 22 branches by the cyclic construction](moore57-partial-graphs) | `python3 moore57-partial-graphs/verify_packet.py`; Lean 4.36.0 + Mathlib on `lean/PotentialSubgraphs.lean` | the kernel of Lean, checked again by `nanoda` (10,020 declarations), and the definition of a potential t-subgraph; for the graphs with many edges about 35 lines of C++ |
| [Arithmetic does not obstruct the missing Moore graph: every identity holds on a unimodular lattice, even around a graph on 1,346 vertices that no Moore graph contains](moore57-arithmetic) | the proof, [nine pages](moore57-arithmetic/Arithmetic-and-the-Missing-Moore-Graph.pdf); `python3 moore57-arithmetic/verify_packet.py` | your own reading of the proof, which uses the local-global principle for quadratic forms; Lean and `nanoda` only for the existence of the lattice |
| [Heilbronn's triangle problem: the known arrangements of 14 points in a square and of 15 and 16 points in a disk are optimal](heilbronn/archived-proofs) | `bash replay.sh` in each of the three packages, from about 17 to 110 core-hours | the checking programs listed in the README of each package, the compiler and the machine; no Lean |
| [The sixth and seventh problems of Busemann and Petty (1956): among convex bodies symmetric about the origin, ellipsoids and only ellipsoids are optimal in the sixth in dimensions 3 to 13 (others had announced 3 to 11 before us) and in every sufficiently high dimension, though the proof does not say from which one on; in the seventh they are asymptotically optimal](busemann-petty) | four proofs: the exact answer to the sixth [in every sufficiently high dimension](busemann-petty/all-bodies/paper.pdf), ten pages, and [in dimensions 3 to 13](busemann-petty/up-to-13/paper.pdf), nineteen; [the earlier note on it](busemann-petty/six/paper.pdf), nine; [the seventh](busemann-petty/seven/paper.pdf), six; `python3 busemann-petty/up-to-13/verify.py` checks the certificates that the second proof uses; `check.py` in each of the other three folders runs numerical checks, which do not prove the theorems | your own reading of the proofs, which cite published theorems; GPT and Claude read all four proofs at different stages, Gemini all but the one for dimensions 3 to 13, and the inaccuracies they found have been corrected; no person has refereed them; no Lean |
| [Ramsey numbers of the 4-cycle versus K_{m,n}](ramsey-c4-k3n) | `python3 ramsey-c4-k3n/verify.py` | the kernel of Lean, the definitions of Mathlib and the statements in Section 11 of that page |
| [Sums of three and four elements of a planar difference set](planar-difference-sums) | the proof on that page; `python3 planar-difference-sums/verify.py` for the small orders | the proof, which cites the theorem of Hasse (Aubry–Perret), and a program of about 480 lines; no Lean |
| [Unconditional fourfold sums of punctured cyclic planar difference sets (k ≥ 5, without assuming Desarguesian)](planar-difference-sums/fourfold) | `python3 planar-difference-sums/fourfold/verification/verify_lean.py --version 4.37.1` | the kernel of Lean 4, `leanchecker`, `leanchecker-paranoid`, and the independent Rust kernel `nanoda`; no Mathlib |
| [Lean proofs of PBD essentiality for 32, 33 and 34 in N_5^∞](pbd-essential-32-33-34) | `bash pbd-essential-32-33-34/verify.sh` | zero-import Lean 4.36.0, `leanchecker`, `leanchecker-paranoid`, and `nanoda` (3,289 declarations); no Mathlib |
| [Lean proofs of Dzido’s R(C_6, K_{1,n}) = n + 5 for n = 13..17](ramsey-c6-star-13-17) | `bash ramsey-c6-star-13-17/verify.sh` | zero-import Lean 4.36.0 (plus independent textbook-definition bridge), `leanchecker`, `leanchecker-paranoid`, and `nanoda` (3,796 declarations); no Mathlib |
| [Non-isomorphic witnesses for small hypermatchings and Baginski’s counting question](baginski-hypermatching) | `bash baginski-hypermatching/verify.sh` | zero-import Lean 4.36.0, `leanchecker`, `leanchecker-paranoid`, and `nanoda` (2,900 declarations) for the non-isomorphic witness pairs and lower bounds; C/Python for exhaustive counts |
| [Cycle partitions of 4-regular graphs with c(G_p) = (4n-8)/9 strictly below Hajós’ bound](hajos-4reg-sharpness) | `bash hajos-4reg-sharpness/verify.sh` | zero-import Lean 4.36.0, `leanchecker`, `leanchecker-paranoid`, and `nanoda` (3,677 declarations) for n = 7, 8, Hamiltonian n = 11 / n ≥ 13, and G_p; Rust for OEIS A006820 exhaustion n = 5..14 |
| [Metric dimension of polytope graphs with leaves on the outer face](polytope-metric-dim-pendants) | `bash polytope-metric-dim-pendants/verify.sh` | zero-import Lean 4.36.0, `leanchecker`, `leanchecker-paranoid`, and `nanoda` (5,773 declarations) for W_5, U_8, and 3-connectivity/bounds of G_{2t}; Python for G_{2t} planar rotation system |
| [Lean proofs for the KTS(15) flower intersection spectrum: IR*[7] = J[7] \ {22}](kts15-flower-intersection) | `bash kts15-flower-intersection/verify.sh` | zero-import Lean 4.36.0, `leanchecker`, `leanchecker-paranoid`, and `nanoda` (6,191 declarations) for trade exclusions, all 56 witness/compatibility checks, soundness, and 38 T0 certs; Rust/Python for 1,792 T1 certs |
| [R(C_4, K_{3,n}) parity-free endpoint characterization and Moore-graph 1-edge completion (upgrade of `ramsey-c4-k3n`)](ramsey-c4-k3n-upgrade) | `python3 ramsey-c4-k3n-upgrade/repair/test_repair.py`; Lean 4.36.0 + `ramsey-c4-k3n/lean/` | Lean 4.36.0 + Mathlib and Rust `nanoda` (31,687 / 31,535 / 21,957 declarations, standard axioms only) |
| [Product Ramsey bound R(K_{2,r+1}, K_{2,b+1}) ≤ r + b + 2m + 1 for 3 ≤ r ≤ b and rb = m² + 1 (no m/r restriction), and R(K_{2,6}, K_{2,11}) = 30, R(K_{2,6}, K_{2,14}) = 35](ramsey-k2-wide-window) | `python3 -IB ramsey-k2-wide-window/verify.py --all` | 46 zero-Mathlib Lean 4.36.0 modules, `leanchecker --from-export`, and Rust `nanoda` (5,492 declarations, 455 theorems) |
| [Independent Lean 4.36.0 verification of no-three-in-line D(75) = 150 (configuration found by Samridh, 2026-12-24, Bielefeld archive)](no-three-in-line-75) | `python3 no-three-in-line-75/verify.py`; Lean 4.36.0 on `Geometry.lean` + `Grid75.lean` | zero-Mathlib Lean 4.36.0, `leanchecker`, `leanchecker-paranoid`, and Rust `nanoda` (2,696 declarations); Python and C++ corroboration |
| [Erdős #65(ii), smaller side 3: certified arithmetic for order bounds of a minimal counterexample of girth at least 12 (n ≥ 82,805; nonbip ≥ 82,824; 4-core ≥ 84,068), and D = 9 sharpness; smaller girth is not covered and Problem #65 remains open](erdos-65-wave3) | `python3 erdos-65-wave3/verify_erdos65_wave3.py`; `lake build` in `erdos-65-wave3/erdos65_wave3_lean436` | zero-Mathlib Lean 4.36.0, `leanchecker`, `leanchecker-paranoid`, and `nanoda` (3,030 declarations) for the 7 arithmetic/outside/odd/D=9 theorems; exact Python `Fraction` for the 585,874-box stationary-coboundary partition; the reduction from graphs to these inequalities is not in the repository |
| [Unconditional two-deletion fivefold sums of cyclic planar difference sets (k ≥ 6), order-5 sixfold sums, and order-6 cyclic nonexistence](planar-difference-sums/fourfold-modular) | Lean 4.37.1 compile of `FourfoldProof/*.lean` + `AllHeadlines.lean`; see `verification/VERIFICATION_RECEIPT.json` | 23 zero-Mathlib Lean 4.37.1 modules, `leanchecker`, `leanchecker-paranoid`, and Rust `nanoda` (7,669 declarations, 11 exported theorems, standard axioms only) |
| [Eleven Ramsey tests for the missing Moore graph of degree 57 (eleven pairs (m, n) with m = 3, 5, 7, 9, 11, 13 for which R(C_4, K_{m,n}) = 3,251 if and only if that graph exists), 15,120-subset rigidity, and quadratic full-plane threshold q ≥ 2m² − 1](moore57-next) | `python3 -IB moore57-next/verify_packet.py`; Lean 4.36.0 + Mathlib `lake env python3 verify.py --nanoda` in `moore57-next/code` | 78 Lean 4.36.0 + Mathlib modules (57 theorems), Rust `nanoda` (32,840 declarations, standard axioms only), 20 mutated negative controls, and 11 witness graphs (114,308,528 pair checks); Moore-57 existence remains open |
| [Takemura primitive-root circulant SNF (Track C): integral Z[G]-equivariant decomposition, mod-d obstruction, p ≤ 10⁷ census (1,630 witnesses), and 40 Lean theorems (p = 23 priority credited to Zixuan He)](takemura-snf-track-c) | `lake build` in `takemura-snf-track-c/takemura_thm3_lean436`; see `verification/VERIFICATION_RECEIPT.json` | zero-Mathlib Lean 4.36.0, `leanchecker`, `leanchecker-paranoid`, and Rust `nanoda` (3,387 declarations, 40 theorems, 6/6 negative controls rejected); paper proofs for cyclotomic bridges and pure-integer census to p ≤ 10⁷ |
| [Independent FIPS 203/204 specification-fidelity audit of `anthropics/formal-math/lattices` (commit `6bb031d7`, 6 Lean 4.36.0 theorems)](lattices-fips-spec-audit) | `lake build` in `lattices-fips-spec-audit/lattices_fips_audit_lean436`; see `verification/VERIFICATION_RECEIPT.json` | zero-Mathlib Lean 4.36.0, `leanchecker`, `leanchecker-paranoid`, and Rust `nanoda` (3,550 declarations, 6 theorems, 5/5 negative controls rejected); primary source audit against commit `6bb031d7` |
| [TT_n-maximal digraphs: Zioło's conjecture of 2000 fails for every n ≥ 4](tt-maximal-digraphs) | the proof on that page; `python3 tt-maximal-digraphs/verify.py` | the proof, whose finite part can be checked by hand; for the exact values a program of about 390 lines that checks every step of the SAT refutations; no Lean |
| [2-factorizations of K_v with M_v - 1 cycles for the last eight v: so for odd v ≥ 11 every number of cycles from (v-1)/2 to M_v occurs, a conjecture of 1999; and K_33 with 47 cycles of length 8, the case left open in 2000](cycle-spectrum) | `python3 cycle-spectrum/verify.py` | about 35 lines of Python for the 2-factorizations, and the theorem of Grannell and Rosa for all other cases |
| [Ultraconnected graphs that are not critical: a conjecture on positive definite completions (Barrett, Johnson and Loewy, 1998) fails with 7 vertices, for exactly three graphs](ultraconnected) | the proof on that page, one page by hand; `python3 ultraconnected/check.py` | your own reading; for "exactly three" about 110 lines of Python in exact fractions |
| [A graph with 10 vertices whose edges split into 9 cliques but not into fewer than 10 maximal ones, while 9 cliques are needed to cover them: a question of 1994](clique-partitions) | `python3 clique-partitions/check.py` | about 40 lines of Python |
| [A 13-regular nut graph with n vertices exists if and only if n is even and n ≥ 18, the next case after degree 12](nut-graphs-13) | the proof on that page; `python3 nut-graphs-13/verify.py` for its 13 starting graphs | half a page by hand and about 45 lines of Python in exact fractions |
| [Total colouring of the powers of cycles C_n^k: the conjecture of Campos and de Mello (2007) for k = 5, 6, 7 and all n](total-colouring) | the proof on that page; `python3 total-colouring/verify.py` for its blocks | half a page by hand and about 25 lines of Python |
| [The genus of K_{m,m,m} □ C_4 for m = 4, ..., 8: 23, 39, 58, 82, 109, the lower bound of Bonnington and Pisanski (2004)](genus-c4) | `python3 genus-c4/verify.py` | about 30 lines of Python that glue the surfaces, and a lower bound of a few lines |
| [Which cycles are graphs of perfect dominating sets: not the hexagon, but C_18, C_30, C_42 and so on, a question of 2008](dominating-cycles) | the proof on that page; `python3 dominating-cycles/family.py`; `no_hexagon.cpp` for the hexagon | half a page by hand; for the hexagon a finite search of about 90 lines of C++ |
| [One-factorizations of regular graphs with 12 vertices: the three numbers left open in 2005, 5,609,408,667, 28,915,372,208 and 32,275,061,928](one-factorizations-12) | `python3 one-factorizations-12/verify.py --run` | a C++ program of about 700 lines that recounts everything from the definition; a second program by another AI model agrees on all 770 intermediate numbers |
| [Minimum degree in Hamiltonian path graphs: Hendry's conjecture of 1988 on three infinite diagonals, with every open case up to 17 vertices](hendry) | the proof of one diagonal on that page; `bash hendry/check.sh` for all three | the kernel of Lean and about 50 lines of definitions |
| [Z-cyclic ordered triplewhist tournaments for 97, 449, 577, 641, 1409 and 3329 players, six of the nine primes left open in 2010](whist) | `python3 whist/verify.py all` | about 30 lines of Python that play the tournaments out |
| [Integral and distance integral complete multipartite graphs with any number of part sizes, a question of 2005; by doubling, the same for the signless Laplacian and Seidel matrices](integral-multipartite) | the proofs on that page; [Lean](integral-multipartite/lean); `python3 integral-multipartite/verify.py` for examples | the kernel of Lean and the statements in it, or the proofs, half a page of algebra each |
| [One sheet that folds into two different boxes: all pairs up to 108 squares but four](one-net-two-boxes) | `python3 one-net-two-boxes/check_again.py`; or [print it](one-net-two-boxes/print-A4.pdf) and fold | about 60 lines of Python, or your own hands; for the pairs up to 86 the table of Qian, Wang, Subercaseaux and Heule |
| [Two different bodies of five points with the same triangles; five and six points of a plane are always determined](five-points) | `python3 five-points/check_again.py`; for the plane `python3 five-points/plane.py` (needs sympy) and `python3 five-points/plane6/plane6.py flat 6` (needs Singular) | about 60 lines of Python; for the plane the Gröbner bases of sympy and of Singular; no Lean |
| [A Kochen–Specker set of 90 directions with five-fold symmetry](ks-90) | `python3 ks-90/check.py ks-90/rays.txt`, `python3 ks-90/check_again.py ks-90/rays.txt` | either of two programs of about 100 lines, exact arithmetic; no Lean |
| [Equidistant points in the sum of two Euclidean spaces](equilateral-l1-sums) | the proof on that page; `python3 equilateral-l1-sums/verify.py` | the proof and a program of about 400 lines of Python, integer arithmetic with outward rounding; no Lean yet |
| [Edge Folkman numbers F_e(4,4;17) = 22, F_e(3,5;12) = 20, F_e(4,4;16) = 24, and a Lean proof of F_e(3,5;13) = 18](folkman) | `python3 folkman/verify.py`; [Lean](folkman/lean) for F_e(4,4;17) and F_e(3,5;13) | the kernel of Lean and the definitions; for the other two the argument on that page and about 300 lines of Python |
| [Five equally spaced numbers on a circle of 125: at most 64 numbers without them](circle-125) | `python3 circle-125/check.py`; `bash circle-125/run.sh 4` | the argument on that page, about 60 lines of Python that write the formulas, and the checker cake_lpr, itself proved correct |
| [Closed labelings of cycles: the last case, n = 14](closed-cycles) | `python3 closed-cycles/verify.py`; [Lean](closed-cycles/lean) | the kernel of Lean and the statement in it, or the argument on that page and about 130 lines of Python |
| [Three Steiner triple systems with a common flower: the last 26 cases](flower-intersections) | `python3 flower-intersections/verify.py` | about 20 lines of Python |
| [R(C4, K_{3,14}) = 26, R(C4, K_{3,15}) = 27, R(C4, K_{2,22}) = 32, and a second proof of R(C4, K_{3,11}) = 22](ramsey-c4-small) | `python3 ramsey-c4-small/verify.py` | about 150 lines of Python that list the cases and write the formulas, and the proof checker drat-trim; no Lean |
| [m^2 subspaces of dimension m/2 in R^m, for every even m](half) | a proof of half a page; `python3 half/check.py`; [Lean](lean) | the proof, or the kernel of Lean and the statement in it |
| [50 subspaces of dimension 4 in R^9 and 70 in R^11](orthoplex) | `python3 orthoplex/verify.py`; [Lean](lean) | the kernel of Lean and the statement in it, or the program and the proof on that page |
| [two more rows on the simplex bound: 39 planes in R^13, 42 in R^14](simplex) | `python3 simplex/verify.py` | the argument on that page, a short program, integer arithmetic of Python |
| [proofs for the starred rows of the table](tight) | `python3 tight/exact.py`, `python3 tight/verify.py` | the arguments on that page, two programs, integer arithmetic of Python |
| [The ternary Golay code places 243 subspaces of dimension 11 in R^22 at equal distances, the largest possible](golay243) | the proof on that page; `python3 golay243/verify.py`; [Lean](lean) | the kernel of Lean and the statement in it (`packing_golay`, `optimal_golay`), or the one-page proof and about 100 lines of Python |
| [35 subspaces of dimension 3 in R^9 on the simplex bound](tight35) | `python3 tight35/verify35.py tight35/cert35.json`; a second program there | either of two programs with the argument at its top, integer arithmetic of Python |
| [eight near misses: recorded packings that stay below the simplex bound, four of them starred in the table](notbound) | `python3 notbound/check.py` | the argument on that page, one program, integer arithmetic of Python |
| [an open row of the table: 63 subspaces of dimension 4 in R^12 on the simplex bound, and better packings for four more open rows](tight63) | `python3 tight63/verify63.py tight63/cert63.json` | the program and the argument at its top, integer arithmetic of Python |
| [<!--gr-count-->1322<!--/gr-count--> packings of subspaces](grassmannian) | `python3 grassmannian/verify.py` | a program of about 110 lines, 40-digit decimal arithmetic of Python, and the table values copied into the files |
| [186 blocks of size 7 that cover every 5-subset of 15 points, as few as the Covering Repository lists](covering-15-7-5) | `python3 covering-15-7-5/verify.py` | about 10 lines of Python |
| [Drawings of K_46, K_74 and K_86 with fewer crossings](rectilinear-crossing) | `python3 rectilinear-crossing/verify.py` | about 25 lines of Python, integer arithmetic |
| [Heilbronn configurations](#heilbronn-triangle-problem), all | `python3 heilbronn/verify.py` | a program of about 100 lines, integer arithmetic of Python |
| Heilbronn configurations with a certificate | Lean, see below | the kernel of Lean and the statement at the end of the file |

## Ramsey numbers of the 4-cycle versus K_{m,n}

R(C4, K_{m,n}) is the least N such that every graph on N vertices contains a 4-cycle or has a K_{m,n} in its complement.

**Theorem.** R(C4, K_{4,n}) = q^2 + q + 2 for n = q^2 - 3q + 4 and every prime power q ≥ 3.

This answers a question of M. Harborth and I. Mengersen. They proved the lower bound in 1996 and wrote that it "seems to be difficult to decide" whether equality always holds. It does.

**Correction (1 January 2027).** We incorrectly listed 22 for n = 8 as new. [Harborth and Mengersen (1996), inequality (19)](https://ajc.maths.uq.edu.au/download/13/ocr-ajc-v13-p119.pdf#page=8) give the lower bound. The upper bound follows from Parsons (1975) and Lortz (2006), as shown by combining [Theorem 1 and Lemma 8 of Lortz’s paper](https://doi.org/10.1016/j.disc.2005.10.037). The first values for which we know of no earlier result are 32, 58, 74 and 92 for n = 14, 32, 44 and 58, respectively. See [Theorem D and Table 2](ramsey-c4-k3n/README.md#1-introduction).

**Theorem.** For every m ≥ 2 and every prime power q ≥ 200m^3, R(C4, K_{m,n}) = q^2 + q + 2 for n = q^2 - (m-1)q + (m-1)(m-2)/2 + 1.

So the lower bound of Harborth and Mengersen for K_{m,n} is the exact value for every m when q is large. For m = 2 and m = 3 they proved this themselves, for every prime power q.

**Theorem.** Let p be the square root of n, rounded up. If n ≥ 1025, then R(C4, K_{4,n}) ≤ n + 4p + 2; if n ≥ 17 and n ≤ (p-1)^2 + p - 1, then R(C4, K_{4,n}) ≤ n + 4p. The bound of 1996 is n + 4p + 3. Both new bounds are attained, for example R(C4, K_{4,27}) = 51.

**Theorem.** R(C4, K_{3,n}) = q^2 + q - 1 for n = (q-1)^2 and every odd prime power q.

The first new values are 29, 55, 89, 131, 181 for q = 5, 7, 9, 11, 13; the bound known since 1996 is q^2 + q. The upper bound is a case of a general theorem: for n = (p-1)^2 + s with p ≤ s ≤ 2p-1 the bound of Harborth and Mengersen, n + 3p + 2, is attained if and only if there is a (p+1)-regular graph of girth at least 5 on n + 3p + 1 vertices (for s = 2p-1 this needs p even). A further theorem ties the case s = p to Moore graphs: R(C4, K_{3,3081}) = 3251 if and only if the missing Moore graph of degree 57 exists.

**Theorem** ([proof](ramsey-c4-kmn)). For every fixed m ≥ 2 and n → ∞, R(C4, K_{m,n}) ≤ n + m√n + m + δ + o(1), where δ = 0 for even m and δ = 1/2 for odd m. For even m this is best possible. The bounds known for all large n have a quadratic function of m in the place of m + δ.

**Theorem** ([proofs](ramsey-c4-kmn)). The same value q^2 + q + 2 holds when K_{m,n} is replaced by F ∨ nK_1, the graph F on m vertices joined to n independent vertices, if the complement of F has a perfect matching (for odd m: a triangle and a perfect matching of the other vertices) and q ≥ 1000m^4. And for every graph F on m vertices, R(C4, F ∨ nK_1) ≤ n + m√n + 2m − 2ν + o(1), where ν is the matching number of the complement of F. For books, F = K_k, this gives the constant 2k; for k = 2 that follows already from a bound of Faudree, Rousseau and Sheehan (1978). The known exact values give 3k/2 infinitely often.

```
python3 ramsey-c4-k3n/verify.py
```

builds the complete Lean 4 proof (Lean 4.36.0, Mathlib v4.36.0, about 8 GB on disk after the first run) and prints the statements with their axioms. `python3 ramsey-c4-k3n/verify.py points` checks only the graphs, in a few seconds. Paper with all proofs: [ramsey-c4-k3n](ramsey-c4-k3n).

## The ternary Golay code and 243 subspaces of R^22

In 1947 Juhani Virtakallio published a system for the Finnish football pools: 729 bets on 11 matches such that every possible result differs from exactly one of them in at most two matches. This is the ternary Golay code, and it is perfect: the 243 patterns of at most two errors fill the space without gaps and overlaps.

**Theorem.** The 243 words of its dual code turn one 11-dimensional subspace of R^22 into 243 subspaces, and all 29403 pairs of them have the same squared chordal distance 243/44. By the simplex bound of Conway, Hardin and Sloane no 243 subspaces of this dimension can be farther apart.

That all distances are equal says the same as that the code is perfect. The proof takes one page: [golay243](golay243), and both the construction and the simplex bound are formally proved in Lean 4 ([lean/OrthoplexPackings/Golay.lean](lean/OrthoplexPackings/Golay.lean)). The smaller cases of the argument are three lines in the plane and 19 three-dimensional subspaces of R^6 (D. Bentley, December 2026).

## Sums of elements of a planar difference set

**Theorem.** Let D be a planar difference set in Z_v, v = k^2 + k + 1, that generates a Desarguesian plane, as all known ones do. The statement "in every translate of D that contains 0, every residue is a sum of four nonzero elements" is true exactly when k ≥ 5; with three elements in place of four it is true exactly when k ≥ 13. For smaller k a single translate may still do it: for k = 9, one of the ten does it with three.

This answers a question of I. Krasikov and J. Schönheim (1990), who proved it for five elements and could not decide it for four; they guessed k > 8 for three, which fails at k = 9 and k = 11. By a theorem of Huang and Schmidt it holds unconditionally for 5 ≤ k ≤ 40. The proof counts the points of a curve of genus one; the orders up to 11 are computed. Page with the proof: [planar-difference-sums](planar-difference-sums).

## TT_n-maximal digraphs

A digraph is TT_n-maximal if it contains no transitive tournament on n vertices, but adding any new arc creates one; arcs in both directions between two vertices are allowed. I. A. Zioło conjectured in 2000 that the least number of arcs of a TT_n-maximal digraph on m vertices is (2m - n)(n - 2), and proved this for n = 3 and for m = n + 1.

**Theorem.** For all n ≥ 4 and m ≥ n + 2 there is a TT_n-maximal digraph on m vertices with (2m - n)(n - 2) - 1 arcs. So the formula holds exactly when n = 3 or m ≤ n + 1.

The smallest counterexample is a tournament on 6 vertices with 15 arcs, and no TT_4-maximal digraph on 6 vertices has fewer; the exact values for (m, n) = (7, 4), (8, 4) and (7, 5) are 19, 22 and 26 instead of 20, 24 and 27. The construction for larger n subdivides one arc of a digraph on 7 vertices again and again: [tt-maximal-digraphs](tt-maximal-digraphs).

## One sheet, two boxes

One sheet of 88 squares folds into a box 1 × 2 × 14 and into a box 2 × 2 × 10. Qian, Wang, Subercaseaux and Heule (2025) found common sheets for all pairs of boxes of equal area up to 86 and named this pair as the first one missing. With two more sheets for area 90, every two boxes with whole sides and equal area up to 92 have a common sheet; up to 108 squares only four pairs, all of area 94, are left without one. [Print it](one-net-two-boxes/print-A4.pdf): [one-net-two-boxes](one-net-two-boxes).

## Five points with the same triangles

There are two sets of five points in space with the same ten distances and the same ten triangles that are not congruent. So a model that adds up energies of pairs and triples of identical atoms cannot tell these two bodies apart. They are the smallest such pair: four points can never do this in any metric space. In a plane neither five nor six points can, eight can, and seven is open: [five-points](five-points).

## A Kochen–Specker set with five-fold symmetry

There are 90 directions in R^3 that form a Kochen–Specker set and that a turn by 72 degrees maps onto themselves. V. Singh asked in December 2026 for the smallest size N(p) of such a set with a symmetry of prime order p; this gives N(5) ≤ 90: [ks-90](ks-90).

## Equidistant points in the sum of two Euclidean spaces

**Theorem.** For all a, b ≥ 1 the space R^a × R^b with the norm |x| + |y| contains a + b + 1 points whose distances are all equal.

In 1971 C. M. Petty conjectured that every normed space of dimension n contains n + 1 equidistant points. The conjecture is open. Roman Karasev asked about the spaces above, hoping for a counterexample, and Aaron Lin proved the statement in 2020 for a ≤ 27 and some other cases; the smallest open ones were (28,40) and (29,39). A few days before us Adrián Vázquez Velasco published a proof for all sufficiently large a + b, by another method ([manuscript](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/540d5820e06f6b2a1f684637407c94cf365247b9/results/discrete-geometry-and-tilings/s1090-karasev-petty-block-norms/PROOF.md)). The theorem says that there is no counterexample among these spaces. The proof builds the points from regular simplices and one new kind of block, whose existence is shown by a short computation in interval arithmetic: [equilateral-l1-sums](equilateral-l1-sums).

## Edge Folkman numbers

F_e(a,b;q) is the least number of vertices of a graph without K_q such that every red and blue colouring of its edges contains a red K_a or a blue K_b.

**Theorem.** F_e(3,5;13) = 18, F_e(4,4;17) = 22, F_e(3,5;12) = 20 and F_e(4,4;16) = 24.

The first value is not new: C. A. Wood found F_e(3,5;13) = 18 with a SAT solver in 2013 ([report](https://github.com/chris-wood/RamseyTheory/blob/c18ccb8a2ff95e4ac604ba36295d53b5ed6e23c1/doc/sat_evaluation/SATreport.tex)); what we add there is a proof checked by Lean. Known before for the others were the bounds 22 to 25 (S. Lin 1972, N. Kolev 2011), at least 20 and at least 24 (N. D. Nenov). The graphs are K_8 + C_5 + C_5, K_12 + C_5 + C_5, K_5 + C_5 + C_5 + C_5 and K_9 + C_5 + C_5 + C_5. Kolev wrote in 2008 that nobody had been able to check the first one, and Nenov asked in 2010 about the last two. The proof is a short lemma and a computation whose every step is checked: [folkman](folkman).

## Five equally spaced numbers on a circle of 125

**Theorem.** If a set of residues modulo 125 contains no five terms a, a+d, a+2d, a+3d, a+4d with d ≠ 0, then it has at most 64 elements. Exactly 5^21 sets reach 64, all built in the same way.

Lorenz and Stephanie Halbeisen asked in 2005 whether the largest subset of Z_{p³} without p terms in progression has (p-1)³ elements for every prime p > 3. They could not decide the first case, p = 5, and wrote that they could not agree on what answer to expect. It is 64 = 4³. For p ≥ 7 the question is open. The proof reduces the case p = 5 to 3682 formulas; each is refuted by a SAT solver, and each refutation is checked by a formally verified program: [circle-125](circle-125).

## Closed labelings of cycles

A closed labeling of a cycle gives distinct elements of GF(2^d) to its vertices so that the sums along the edges are again exactly these elements.

**Theorem.** The cycle C_14 has no closed labeling. So C_n has one if and only if n is not one of 4, 5, 6, 8, 11, 14.

R. E. Jamison and D. Zheng settled all other lengths in 1992 and left n = 14 open. The search needs 47,055 cases and two seconds: [closed-cycles](closed-cycles).

## Three Steiner triple systems with a common flower

For which k are there three Steiner triple systems STS(2r+1) with a common flower, any two of which share exactly the same k further triples? H. Amjadi and N. Soltankhah answered this in 2020 for all r, except for 26 pairs (r,k) with r = 6, 7, 9, 24.

**Theorem.** All 26 occur. So for r ≥ 9 every k is possible that is not excluded for trivial reasons. The systems are given explicitly: [flower-intersections](flower-intersections).

## Fourteen points in a square, fifteen and sixteen in a disk

Mark Beyleveld's arrangement of 14 points in a square, found in 2006, is optimal in Heilbronn's triangle problem, and it is the only optimal one. The smallest triangle has area 0.0243039796..., the smallest positive root of 320A³ + 768A² − 60A + 1, a form found by Rhys Chappell. The proof follows his method: [heilbronn-square-14](https://github.com/BIOSxDELIRIUM/heilbronn-square-14).

David Cantrell's arrangements of 15 and of 16 points in a disk, found in 2006 and 2007, are optimal in Heilbronn's triangle problem, and each is the only optimal one. The proofs use the method and the program of Rhys Chappell and have their own repositories: [heilbronn-disk-15](https://github.com/BIOSxDELIRIUM/heilbronn-disk-15), [heilbronn-disk-16](https://github.com/BIOSxDELIRIUM/heilbronn-disk-16). Copies of all three are archived with this repository: [heilbronn/archived-proofs](heilbronn/archived-proofs).

## Half-dimensional subspaces in every even dimension

**Theorem.** For every even m there are m^2 subspaces of dimension m/2 in R^m whose pairwise squared chordal distances are all at least m/4. By the orthoplex bound no arrangement of more than m(m+1)/2 such subspaces can do better.

The first new case is 36 three-dimensional subspaces of R^6. J. H. Conway, R. H. Hardin and N. J. A. Sloane found 34 that meet the bound there, numerically, in 1996. The formula is explicit, and the proof takes half a page: [half](half). For some m the largest possible number, m^2 + m - 2, was known before, by other constructions: when m is a power of 2 (Shor and Sloane, 1998) and when m = 8l with a Hadamard matrix of order 4l (Kocák and Niepel, 2017; D. E. Speyer, [MathOverflow](https://mathoverflow.net/a/450875), 2023).

The theorem is proved in Lean 4 for all m at once: [lean](lean).

If a Hadamard matrix of order m exists (4 divides m), there are even m^2 + m - 2 such subspaces, the largest number the bound allows: [half](half). Such matrices are reported for every multiple of 4 below 3452. This part is not in Lean.

## 50 subspaces of dimension 4 in R^9 and 70 in R^11

**Theorem.** 50 four-dimensional subspaces of R^9 can have all pairwise squared chordal distances at least 20/9, and 70 four-dimensional subspaces of R^11 can have them at least 28/11. By the orthoplex bound of Conway, Hardin and Sloane (1996) no arrangement of these sizes can do better.

Before, packings that agree with the bound to ten decimals were listed only up to 49 subspaces (N. J. A. Sloane's collection, 1997) and 69 subspaces (B. Meadows, November 2026), see [Henry Cohn's table](https://cohn.mit.edu/grassmannian). We found no earlier packing of 50 or 70 that meets the bound, but our literature search was short. Since 23 December 2026 the table lists both rows as closed and cites this repository, also for the exactness of five neighbouring rows ([archived copy](https://web.archive.org/web/20261223002724/https://cohn.mit.edu/grassmannian/)).

```
python3 orthoplex/verify.py
```

prints THEOREM VERIFIED after an exact check in integer arithmetic (about a minute). The same theorem is proved in Lean 4: [lean](lean). Statements, the full proof, sources and a limit for the number of subspaces in every dimension: [orthoplex](orthoplex).

## Proofs for the starred rows

In [Henry Cohn's table](https://cohn.mit.edu/grassmannian) a star says that a value agrees with a bound to ten decimals. For 56 starred rows with more than (m-1)(m+2)/2 + 1 subspaces no proof was named that the bound is met exactly. Now there are proofs for all of them: [tight](tight). Most of these packings were found by N. J. A. Sloane, R. H. Hardin and J. H. Conway in the 1990s.

## <!--gr-count-->1322<!--/gr-count--> packings of subspaces

For [Henry Cohn's table](https://cohn.mit.edu/grassmannian) of Grassmannian packings: on <!--gr-day-->1 January 2027<!--/gr-day-->, <!--gr-beats-->10<!--/gr-beats--> packings here had a larger smallest distance than the table and <!--gr-at-->269<!--/gr-at--> were at the value the table then showed. The searches started from coordinates that others made public. These are better values, not final ones: [grassmannian](grassmannian).

## Heilbronn triangle problem

<!--count-->11<!--/count--> entries of the public table stand in the name of the lab.

Place n points in a region so that the smallest triangle formed by any three of them is as large as possible.
The public table [math.tejstead.com/heilbronn](https://math.tejstead.com/heilbronn) keeps the best known values for n up to 100 in four regions.
On <!--day-->31 December 2026<!--/day--> the lab held <!--count-->11<!--/count--> of its entries (<!--shapes-->circle 5, convex 6<!--/shapes-->).
These are best known values, not final ones, and they change fast: of the 80 entries listed here at 11:23 UTC on 22 December 2026, 13 had been improved by Nathan Sudermann-Merx by 17:00 UTC.
A scheduled job updates this list from the table, and entries improved by other people drop out. It can be hours behind; the table itself is right.
Every entry was accepted there after the site's own exact check: [merged submissions](https://github.com/tejstead/heilbronn-site/pulls?q=is%3Apr+author%3ABIOSxDELIRIUM+is%3Amerged).

### Check it yourself

```
python3 heilbronn/verify.py
```

The script needs nothing but Python. It reads the coordinates as exact fractions, tests the region, measures every triple of points and compares the smallest triangle with the stated value, to the last of about 30 decimals. There is no floating point in it.

For <!--lean-->11<!--/lean--> current entries we supply standalone Lean 4.36 certificate sources. The first command above also rebuilds the expected text in memory and checks that every point file has exactly its matching source. To run the [Lean kernel](https://lean-lang.org/install/) on any row, follow the link in the table and use its file name. A fixed example remains available even after the standings change.

```
lean +leanprover/lean4:v4.36.0 heilbronn/lean/Reference44.lean
```

The fixed [44-point example](heilbronn/lean/Reference44.lean) is the [historical Square44 certificate](https://github.com/BIOSxDELIRIUM/records-and-proofs/blob/d572c56eb38b601abc2a7b3cebc0f34712a39d78/heilbronn/lean/Square44.lean). It is excluded from the current count. Its old comparison uses a literal reference value and 17 decimal places. The last line of its Lean output must be `'Square44.record' depends on axioms: [propext]`.

The [generator](heilbronn/certify.py) preserves **all decimal digits** of the current point files by clearing a common power of ten. The final theorem in each current file proves the number and distinctness of points, region checks, a positive lower bound for the absolute determinant of every triple, and a triple attaining that bound. It also proves the integer inequalities for rounding the indicated ratio down to 32 places. For a free convex region the check includes the supporting boundary and its signed doubled area. For a disk the certified ratio is triangle area **before** division by π. The Python verifier separately encloses π, checks normalization and compares with the source value. Neither check establishes global optimality or present-day precedence.

The public verification workflow compiles all files in `heilbronn/lean/` with the original axiom check. To exercise updates and failure cases in a temporary directory run `python3 heilbronn/test_refresh.py`.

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
| 74 | 0.001287100911487355 | [yes](heilbronn/lean/Circle74.lean) |
| 76 | 0.001249156133280527 | [yes](heilbronn/lean/Circle76.lean) |
| 84 | 0.001036292900031984 | [yes](heilbronn/lean/Circle84.lean) |
| 85 | 0.001015171207306381 | [yes](heilbronn/lean/Circle85.lean) |
| 86 | 0.001003519408526297 | [yes](heilbronn/lean/Circle86.lean) |

### Convex

| n | value | Lean certificate |
|---|---|---|
| 73 | 0.001327290370374342 | [yes](heilbronn/lean/Convex73.lean) |
| 82 | 0.001095340895767914 | [yes](heilbronn/lean/Convex82.lean) |
| 83 | 0.001074222044935657 | [yes](heilbronn/lean/Convex83.lean) |
| 86 | 0.001014703445690860 | [yes](heilbronn/lean/Convex86.lean) |
| 87 | 0.000996474955699539 | [yes](heilbronn/lean/Convex87.lean) |
| 91 | 0.000896195978754054 | [yes](heilbronn/lean/Convex91.lean) |
<!--/table-->

## License

MIT. The Heilbronn coordinates are the lab's own submissions, in the form published in [tejstead/heilbronn-site](https://github.com/tejstead/heilbronn-site).
