# Eleven Ramsey tests for the missing Moore graph

[Read the nine-page working paper](Eleven-Ramsey-Tests.pdf) · [Editable source](eleven.typ) · [По-русски](RU.md) · [Proof manifest](checks/final/Full.receipt.json)

This packet gives graph-theoretic criteria and exact Ramsey results. Whether the Moore graph of degree 57 exists remains open. The manuscript is a local AI-assisted research draft from BIOS × Delirium. It has not been submitted for external review. The packet makes no claim of priority.

## Main result

Write $R_m(n)=R(C_4,K_{m,n})$. In every entry below, $R_m(n)=3251$ is equivalent to Moore existence. When it exists, the good graphs on 3,250 labelled vertices have the form shown. A good graph contains no four-cycle and its complement contains no indicated complete bipartite graph.

| m | n | If the graph does not exist | Good graphs on 3,250 vertices |
|---:|---:|---|---|
| 3 | 3081, 3082 | 3243–3249, 3244–3250 | Moore, then Moore minus at most one edge |
| 5 | 2973, 2974 | 3233–3249, 3234–3250 | Same |
| 7 | 2869, 2870 | 3226–3249, 3227–3250 | Same |
| 9 | 2769, 2770 | 3219–3249, 3220–3250 | Same |
| 11 | 2673, 2674 | 3212–3249, 3213–3250 | Same |
| 13 | 2581 | 3205–3250 | Moore |

Deleting even one edge of a Moore graph forces at least 15,120 distinct 13-element small sides of copies of $K_{13,2581}$ in the complement. The last row gives neither a classification at 2582 nor an exclusion of the value 3250 at 2581.

The earlier [version 7 of the lab's paper](https://github.com/BIOSxDELIRIUM/records-and-proofs/blob/867c291f44230a3e160eee113b1ecaf5785ad417/ramsey-c4-k3n/README.md) already gives the first triple criterion. The packet also includes the prior second-triple reduction and the internal extension to five vertices. The steps through seven, nine, eleven and thirteen, including the quantitative rigidity result, are in the present note. The [companion argument](code/Related-results.md) describes the shorter descent, the Baer subplane construction and the sufficient quadratic threshold in the full-plane family. Those exact values do not depend on Moore existence.

## Quick reproduction

Use Python 3.9 or newer. These commands need no external packages.

    python3 verify_packet.py
    python3 checks/arithmetic.py
    python3 checks/analogues.py
    python3 witnesses.py

The first command verifies all file hashes and reads the archived graph data. The second checks the numerical inequalities in the paper. The third checks the edge argument in existing smaller graphs. The last command generates **all eleven** lower-bound examples, checks all ordered-data invariants and runs four corruption controls. It performs 114,308,528 unordered pair tests, counting one graph pass and one cover-row pass. It never enumerates all thirteen-sets. To save another copy choose a fresh output directory with the optional flag.

    python3 witnesses.py --save regenerated

Each compressed JSON in witnesses contains zero-based sorted adjacency and cover lists. The digest in [checks/witnesses.json](checks/witnesses.json) refers to the uncompressed canonical JSON. Different compressors can produce different bytes.

## Formal replay

The compiler is Lean 4.36.0. The dependency lock pins Mathlib to fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The initial dependency setup needs a working Lean installation and the pinned Mathlib packages. From inside code, with the pinned packages and their compiled artifacts available, run

    lake env python3 verify.py

For the additional kernel check, with leanexport and nanoda_bin available, run

    lake env python3 verify.py --nanoda

A local Mathlib installation can be reused by passing --deps followed by a text file containing the dependency-only LEAN_PATH. The program builds all project modules into an empty temporary directory and prints its path. It checks the declared axioms and requires all twenty altered statements to fail with type mismatches. These failures test the statement bindings. They do not by themselves prove that every altered statement is false.

The delivered [complete replay](checks/final/audit.json) contains 78 modules, 57 named results and 32,840 kernel declarations including dependencies. It used no nonstandard axioms. The [earlier core run](checks/audit.json) compiled 71 modules and exported 49 named results, with 32,716 kernel declarations. It can be repeated with --core. These totals overlap.

## Reading the code

* [TenTests](code/TenTests.lean) covers the first ten equivalences, the corresponding graph classifications, five excluded values and ten lower bounds.
* [Thirteen](code/Thirteen.lean) proves the eleventh equivalence. [RigidThirteen](code/RigidThirteen.lean) proves the final classification. [RigidMultiplicity](code/RigidMultiplicity.lean) proves the 15,120 bound.
* [ElevenStep](code/ElevenStep.lean) contains the second count over the low-degree set. [OddStar](code/OddStar.lean) contains the local two-vertex estimate.
* [SharpE](code/SharpE.lean) proves the sufficient condition $q\ge 2m^2-1$ for the full-plane result. [BaerBoth](code/BaerBoth.lean) covers the two simultaneous values. [SharpEnd](code/SharpEnd.lean) gives the general band theorem.
* [BaerMoore](code/BaerMoore.lean) and [BaerUniform](code/BaerUniform.lean) prove additional cut bounds subject to their stated hypotheses. The geometry used to supply those hypotheses is not part of the Ramsey equivalences.
* [Article.lean](checks/Article.lean) and [Mutate.lean](checks/Mutate.lean) are an additional auditor's specializations and negative controls on the core run. The test logs describe a separate replay. They are outside the default build.

See [sources and prior work](code/Sources.md) for the distinction between prior results and the present work.

The source license accompanying the previous proof modules is retained in [code/LICENSE](code/LICENSE).
