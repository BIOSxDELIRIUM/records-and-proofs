# Independent Lean 4.36.0 Verification of the No-Three-in-Line Grid Bound $D(75) = 150$

**Author:** BIOS × Delirium Research Lab  
**Verification:** Zero-Mathlib Lean 4.36.0 + `leanchecker` + `leanchecker-paranoid` + Rust `nanoda_bin` (`2696` declarations, only `{propext, Classical.choice, Quot.sound}`; zero `sorry`, zero `native_decide`, zero `Lean.ofReduceBool`)

## Attribution and Scope

The 150-point $75 \times 75$ no-three-in-line configuration itself was **not** discovered by our lab: it was found by **Samridh** (announced 24 December 2026, symmetry class rct4; simulated-annealing programs written with AI and run on GPUs). We took it from the public Bielefeld University no-three-in-line archive ([Achim Flammenkamp, no3in](https://wwwhomes.uni-bielefeld.de/achim/no3in/readme.html#06), entry dated 2026-12-24, configuration file [n75_rct4.few](https://wwwhomes.uni-bielefeld.de/achim/no3in/download/configurations/n75_rct4.few)). No priority for the configuration is claimed.

This package provides an independent, self-contained formal proof in zero-Mathlib Lean 4.36.0 establishing both the lower bound ($150$ points in $\{0, \dots, 74\}^2$ with no three collinear) and the pigeonhole upper bound ($\le 2n = 150$), corroborated by independent Python and C++ checkers.

## Summary of Formalized Theorems

| Lean Declaration | File | Formal Statement |
|---|---|---|
| `Grid.Indep`, `Grid.Free`, `Grid.Fits` | [`Geometry.lean`](Geometry.lean) | Non-zero $3 \times 3$ determinant condition `left p q r != right p q r` on `Nat × Nat`, duplicate-free point lists inside `[0, n) × [0, n)`, and pairwise non-collinearity of all distinct triples. |
| `Grid.row_capacity` | [`Geometry.lean`](Geometry.lean) | Any duplicate-free no-three-in-line list has at most 2 points in any row $x = t$. |
| `Grid.upper` | [`Geometry.lean`](Geometry.lean) | For every $n \in \mathbb{N}$ and every `L : List P` with `Fits n L`, `L.length <= 2 * n`. |
| `N75.exact_value` | [`Grid75.lean`](Grid75.lean) | `(∃ L : List P, Fits 75 L ∧ L.length = 150) ∧ (∀ L : List P, Fits 75 L → L.length ≤ 150)`. |

## Independent Checks

- **Multi-kernel Lean replay:** Compiled from source with Lean 4.36.0 (`Geometry.lean` + `Grid75.lean`), exported via `leanexport`, and independently checked by `leanchecker`, `leanchecker-paranoid`, and Rust `nanoda_bin` (`2696` declarations, `0` errors, axioms strictly `{propext, Classical.choice, Quot.sound}`; see [`verification/VERIFICATION_RECEIPT.json`](verification/VERIFICATION_RECEIPT.json) and [`verification/nanoda.log`](verification/nanoda.log)).
- **Independent Python & C++ checks:** [`verify.py`](verify.py) checks all $\binom{150}{3} = 551,300$ triples in [`data/n75.json`](data/n75.json); [`linecheck.cpp`](linecheck.cpp) normalizes all $\binom{150}{2} = 11,175$ line equations $Ax + By = C$ and confirms all 11,175 lines are distinct.

## Reproducibility

```bash
lean -o Geometry.olean Geometry.lean && LEAN_PATH=. lean -o Grid75.olean Grid75.lean
python3 verify.py
c++ -std=c++20 -O2 linecheck.cpp -o /tmp/linecheck && /tmp/linecheck 75 150 data/n75.txt
```
