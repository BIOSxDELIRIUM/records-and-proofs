# Three edge Folkman numbers in Lean 4

Lean v4.36.0, Mathlib v4.36.0. Zero `sorry`, zero custom axioms, and zero `native_decide` in `Solution.lean`, `SolutionK5.lean`, and all proof modules (`Folkman/`). `Challenge.lean` and `ChallengeK5.lean` are Lean `comparator` problem-statement stubs and intentionally contain `sorry`; neither is imported by `Solution*.lean` or `tools/Axioms*.lean`.

| theorem | file | statement |
|---|---|---|
| `Folkman.edgeFolkman_3_5_13` | Solution.lean | F_e(3,5;13) = 18 |
| `Folkman.edgeFolkman_4_4_17` | Solution.lean | F_e(4,4;17) = 22 |
| `Folkman.not_arrows_K7_Q` | Solution.lean | K_7 + Q does not arrow (3,5) |
| `Folkman.edgeFolkman_3_5_12_le` | SolutionK5.lean | F_e(3,5;12) ≤ 20 |

The definitions are in `Folkman/Defs.lean`; `Challenge.lean` and `ChallengeK5.lean` repeat them next to the statements.

    lake exe cache get
    lake build                                  # the first three (Solution.lean)
    lake env lean tools/Axioms.lean             # 5 theorems: propext, Classical.choice, Quot.sound
    lake build SolutionK5                       # the fourth (requires generated Folkman/data/K5, ~1h CPU)
    lake env lean tools/AxiomsK5.lean           # 2 theorems: propext, Classical.choice, Quot.sound

## How the proof is organised

- `Check.lean`: a checker for refutations by unit propagation, and its correctness. A clause is a number, the kernel
  computes with its fast operations on numbers. The clauses are the leaves of a fixed tree, so the steps are checked in
  separate theorems of about 15,000 hints each.
- `Normal.lean`: the conditions of a normalised colouring, and the proof that they give the clauses. Every clause has a name
  ("this list of vertices is no red clique", ...); its literals are computed from the name.
- `Load.lean`: two commands that read `Folkman/data/*.txt` and state the theorems `case_...`, one for every choice of the
  class sizes: there is no good colouring in normal form. The files are not trusted.
- `Ramsey.lean`: R(3,4) ≤ 9 and Lemma 1, every vertex of K_m sends one colour to some pentagon.
- `Exists.lean`: every good colouring has a normal form (turn the pentagons, sort the vertices of K_m).
- `Lower.lean`: Lin's bound for the chromatic number and Nenov's inequality |V| ≥ χ + 4.
- `Upper.lean`, `Main.lean`, `Control.lean`: the assembly.

The data for the fourth theorem (123 MB) are not in this repository. The data files are made by `tools/export.py` from the refutations that `verify.py --write 3 5 3` and so on write to `proofs/`:

    python3 tools/export.py 3 5 2 K8_2C5-3_5.json.xz  Folkman/data/K8  2
    python3 tools/export.py 4 4 2 K12_2C5-4_4.json.xz Folkman/data/K12 8
    python3 tools/export.py 3 5 3 K5_3C5-3_5.json.xz  Folkman/data/K5  24
