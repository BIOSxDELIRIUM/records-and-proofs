# Sources and scope of the comparison

## The displayed bound

[Stanisław P. Radziszowski, *Small Ramsey Numbers*, revision 18, §3.3.2(j), page 24](https://www.cs.rit.edu/~spr/ElJC/ejcram18.pdf#page=24) records the upper bound of Roland Lortz and Ingrid Mengersen for complete bipartite targets with one part of size two. In its notation use $n=b+1$ and difference $b-r$. The product assumptions imply $b-r\ge2$. The resulting displayed bound is

$$4(b+1)-2(b-r)-3=2(r+b)+1=N+s,\qquad s=r+b-2m.$$

Here $s$ is the auxiliary factor in $r s=(m-r)^2+1$. The survey uses that letter for its difference parameter.

The journal reference is [R. Lortz and I. Mengersen, *Off-diagonal and asymptotic results on the Ramsey number r(K₂,ₘ,K₂,ₙ)*, Journal of Graph Theory 43 (2003), 252–268](https://doi.org/10.1002/jgt.10118). The metadata, abstract and survey statement were available. The full journal paper was unavailable for this review.

## The exact numerical test

The [counting note by Alejandro Zarco](https://github.com/alejandrozarco/ramsey-cells/blob/8f312daba759ad8655657e44bfcd76251dc0e7ff/k211k25-n28/counting/PROOF_NOTE.md) credits the three local tests to Lortz and Mengersen in a correction dated 16 September 2026. It cites Lemmas 2.2(1), 2.2(2) and 2.3. The numbering is reported here through this secondary source. The [corresponding Python implementation](https://github.com/alejandrozarco/ramsey-cells/blob/8f312daba759ad8655657e44bfcd76251dc0e7ff/k211k25-n28/counting/counting_bound.py) tests individual degree pairs in the opposite colour order. The archive is [ramsey-cells v1.1](https://doi.org/10.5281/zenodo.23234619).

For a root with red degree $d$ and blue degree $k$, write $f(x)=\max(0,x)\max(0,x-1)$. The predicate `BiRamsey.LM` in [Moments.lean](Moments.lean) requires

$$
 dk\le bd+rk,
$$

$$
 d f(k-b)+k f(k-b-1)\le r f(k),
$$

$$
 k f(d-r)+d f(d-r-1)\le b f(d).
$$

The first condition follows from counting cross edges. The others count ordered pairs in the two neighbourhoods. The Lean proof derives all three from the colour caps. They require no consistency between distinct roots.

[Comparison.lean](Comparison.lean) shows that $(d,k)=(r+m,b+m)$ passes these tests at host order $N$ and that every nonnegative pair with $1+d+k=N+1$ fails. [Product.lean](Product.lean) proves this comparison and the structural upper bound together. The gain is therefore **one vertex relative to this precise numerical test**, and $s$ vertices relative to the displayed linear expression. These statements leave open other uses of the original techniques, stronger prior results and the history of each individual pair.

## Exactly which degrees survive

[ScalarBand.lean](ScalarBand.lean) proves that the complete set of red degrees allowed by this test at host order $N$ is

$$\{r+m-1,\ r+m,\ r+m+1\}.$$

For the two outer values the slack in the cross-edge inequality is 2. In the red ordered-pair test, the right side minus the left side at the lower and upper degree respectively is

$$ bm+b+m^2+4m+1,\qquad 5b(m-1)+5m^2-8m+1. $$

Both are positive for the admissible parameters. The other ordered-pair test follows by interchanging the colours. The finite scan in [small-rows.csv](receipts/small-rows.csv) is a separate check of this phenomenon below $m=130$.

## The lower examples

* [Lower29.lean](Lower29.lean) encodes [Zarco's 29-vertex colouring](https://github.com/alejandrozarco/ramsey-cells/blob/8f312daba759ad8655657e44bfcd76251dc0e7ff/k2x11-k2x6-lb30/witness/witness_k2x11k2x6_n29.txt) with its colour 2 designated red. The known construction supplies the sharp lower end for the first parameter pair.
* [Seeds.lean](Seeds.lean) supplies two cyclic sum colourings obtained locally. The order-29 pattern came from a search by single-residue transpositions. A different vertex degree distinguishes this graph from the archived Zarco example. The order-34 construction is recovered by [search34.py](search34.py). Both are proved directly from their shift counts, without trusting the discovery method. No claim is made that the designs, the use of sum colourings, or the resulting values are new.

This is a local proof and verification packet. Publication priority has not been established.
