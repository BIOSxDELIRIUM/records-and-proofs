# A product bound for ordinary two-colour Ramsey numbers

For **every** integer triple with 3 ≤ r ≤ b and rb = m² + 1, m ≥ 0, this packet proves

$$ R(K_{2,r+1},K_{2,b+1}) \le r+b+2m+1. $$

The right side is the ceiling of $(\sqrt r+\sqrt b)^2$. The result has **no restriction on the ratio m/r**. It includes fixed r = 5 and arbitrarily large m. No auxiliary nonsquare assumption occurs in the final statement.

[PROOF.md](PROOF.md) explains the upper argument. [SUMS.md](SUMS.md) gives both small constructions, their elementary checks and their Lean statements. [MATRICES.md](MATRICES.md) explains the packing characterization and the exclusion of all circulant lower examples. [ATTRIBUTION.md](ATTRIBUTION.md) records the exact comparison with earlier counting bounds, the sources and the limits of the literature check. No publication priority is asserted.

## Results

| Statement | Lean declaration | File |
|---|---|---|
| Ordinary complete host of any sufficient order, arbitrary symmetric Boolean edge colouring | BiRamsey.Ordinary.square_plus_one | [Paint](Paint.lean) |
| Bound on a list of distinct vertices, together with the numerical comparison | BiRamsey.squarePlusCounts | [Product](Product.lean) |
| The three scalar tests admit exactly the degrees r+m−1, r+m and r+m+1 at the stated endpoint | BiRamsey.exactScalarWindow | [ScalarBand](ScalarBand.lean) |
| R(K₂,₆, K₂,₁₁) = 30, both directions for every host size | BiRamsey.Ordinary.exact30 | [Exact](Exact.lean) |
| R(K₂,₆, K₂,₁₄) = 35, both directions for every host size | BiRamsey.Ordinary.exact35 | [Results](Results.lean) |
| A sufficient condition for equality using cyclic sum colourings | BiRamsey.Ordinary.sharpSum | [Cyclic](Cyclic.lean) and [Results](Results.lean) |
| A colouring in the two-degree band exists exactly when a compatible packing matrix exists | BiRamsey.Completion.existence | [Completion](Completion.lean) |
| Sufficient condition for equality from a symmetric binary matrix, with no cyclic hypothesis | BiRamsey.Ordinary.sharpPacking | [Critical](Critical.lean) |
| No translation-invariant avoiding example at the preceding order, valid for a commutative Latin square with identity | BiRamsey.Completion.Table.noPattern | [Latin](Latin.lean) and [Circulant](Circulant.lean) |
| Direct subgraph conclusion for every circulant colouring of order r+b+2m | BiRamsey.Ordinary.circulantBound | [Critical](Critical.lean) |
| R(K₂,₁₈, K₂,₁₇₉) ≤ 306, with 4m+5 = 225 | BiRamsey.Ordinary.formerlySquare | [Results](Results.lean) |
| Fixed r = 5, m = 5k+7 for arbitrary k ≥ 0 | BiRamsey.Ordinary.fixedFive | [Results](Results.lean) |

The first theorem has this type in Lean.

~~~lean
theorem square_plus_one (r b m n : Nat) (lo : 3≤r) (ord : r≤b)
    (prod : r*b=m^2+1) (large : r+b+2*m+1≤n) :
    ∀ paint : Fin n → Fin n → Bool, (∀ i j, paint i j = paint j i) →
      Copy paint true (r+1) ∨ Copy paint false (b+1)
~~~

A copy has two distinct centres and the designated number of distinct leaves disjoint from them. Only edges between centres and leaves matter. Loop colours are arbitrary. These are ordinary Ramsey numbers for a complete host.

The upper endpoint is one vertex below the result from the three stated scalar tests. The difference from the broader linear expression is r+b−2m. Bounds for individual parameter pairs elsewhere in the literature can be sharper.

## Reproduce

The packet needs the Lean 4.36.0 distribution and Python 3.10 or later. No Mathlib, graph solver, training run or downloaded data are required. Use a fresh extraction to preserve the supplied receipts. Verify its contents before rerunning.

~~~sh
shasum -a 256 -c SHA256SUMS
python3 -IB verify.py --all
~~~

The default command without flags builds from source and invokes the stock leanchecker on each of the 46 modules. It records all 455 named theorem axiom lists and runs 29 positive and 20 negative controls. The option `--nanoda` additionally verifies the seven main statements and their dependencies with Nanoda. The option `--all` covers every named theorem and additionally feeds the exported proof terms back through the stock kernel. All runs start with an empty temporary directory and operate serially.

The additional checks require nanoda_bin, leanc and the pinned Lean export sources. The memory-saving export route in [verify.py](verify.py) rebuilds a temporary copy of the official export writer with narrower imports and smaller initial hash tables. It verifies the source digests and leaves the installed toolchain untouched. Neither the kernel nor Nanoda is altered. The optional `--stock-exporter` selects the installed executable on machines with more memory. See [RUN_NOTES.md](RUN_NOTES.md) for the measured difference.

Together the [initial check](receipts/initial.log) and [completed replay](receipts/summary.log) report all 46 module checks, the controls and 5,492 declarations accepted by Nanoda. The [stock kernel](receipts/from-export.log) also accepted the complete export. [receipts/lean.log](receipts/lean.log) lists the allowed standard axioms. [receipts/negative.log](receipts/negative.log) records the intended failures. Empty positive and leanchecker logs indicate successful silent runs. The supplied strict local source audit in [receipts/gate.json](receipts/gate.json) is additional evidence and plays no role in the proof.

## Supplementary checks

~~~sh
python3 -IB coefficients.py
python3 -IB check_thresholds.py
python3 -IB search34.py
python3 -IB check_sums.py
~~~

* [coefficients.py](coefficients.py) regenerates the small coefficient table and compares the text with [Early.lean](Early.lean). The kernel independently verifies all 169 relevant rows in [Sweep.lean](Sweep.lean). For m ≥ 130, [Linear.lean](Linear.lean) proves coverage with one explicit integer parameter.
* [check_thresholds.py](check_thresholds.py) enumerates the product variables in a different order and checks 259,771 single-root degree choices in these 169 cases. The [per-product table](receipts/small-rows.csv) includes 150 pairs outside the earlier restriction 3m ≤ 4r+2 and seven for which 4m+5 is square. Their inclusion in this finite comparison is independent of the proof for unbounded m.
* [search34.py](search34.py) recovers the 13 residues of the order-34 example. [check_sums.py](check_sums.py) checks [all 561 pairs](receipts/pairs34.csv) and [all 406 pairs](receipts/pairs29.csv) of the two sum colourings. All 967 single-edge flips violate at least one cap. All 477 substitutions of a single residue fail the sufficient overlap test. Only the explicit graphs are covered by these local mutation statements.
* [Shift.lean](Shift.lean) and [Lower29.lean](Lower29.lean) give another check of the lower endpoint 29 using the archived colouring by Alejandro Zarco. [Results.lean](Results.lean) formally distinguishes this example from the sum colouring by a degree difference.

The supplementary Python scripts do not enter the Lean dependency graph.
