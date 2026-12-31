# Sharp lower examples from cyclic sums

Let $n=r+b+2m$, $h=r+m$ and $S\subseteq\mathbb Z/n\mathbb Z$ have size $h$. Suppose that each nonzero residue $d$ satisfies

$$ |S\cap(S+d)|\le r. $$

For distinct vertices $i,j$, make $ij$ red exactly when $i+j\pmod n$ lies in $S$. All other edges are blue. Commutativity makes this an undirected colouring.

For a vertex $i$, first include every possible column, even its own, and write $B_i=S-i$. Each $B_i$ has size $h$. Two distinct rows meet in at most $r$ positions because the intersection is a nonzero shift overlap. Their complements meet in at most

$$ n-2h+r=b $$

positions. Discarding the diagonal can only reduce either count. Thus there is no red $K_{2,r+1}$ and no blue $K_{2,b+1}$. With the product hypothesis $rb=m^2+1$ and $3\le r\le b$, the upper theorem proves equality at $n+1$.

The key freedom is the diagonal of the auxiliary incidence matrix. Its row sum is constant, but after the diagonal is deleted the graph can have two different degrees. This is useful when a regular construction is difficult to find.

[Cyclic.lean](Cyclic.lean) proves this whole implication for an arbitrary mask, including the shift permutation, the overlap calculation and the bound for the complementary colour. [Seeds.lean](Seeds.lean) verifies the following masks. Bit zero is the coefficient of $2^0$ and indicates membership of residue zero. [Results.lean](Results.lean) combines each construction with the unconditional upper result for all finite host sizes.

## R(K₂,₆, K₂,₁₄) = 35

Here $r=5$, $b=13$, $m=8$ and $5\cdot13=8^2+1$. Take

$$ S=\{0,1,2,5,13,18,20,21,24,25,27,29,33\}\subseteq\mathbb Z/34\mathbb Z. $$

The mask is 9314770983. The overlaps at shifts 1 through 17 are

~~~text
5 5 5 5 5 5 5 5 5 3 5 5 4 5 5 5 2
~~~

The rest follow from $d\leftrightarrow -d$. The 216 red edges give degree 12 at ten vertices and degree 13 at the other 24. [The full pair table](receipts/pairs34.csv) independently gives maxima 5 in red and 13 in blue over 561 unordered pairs.

The search used the two layers of $\mathbb Z/2\mathbb Z\times\mathbb Z/17\mathbb Z$. The even layer has residues $\{0,1,2,3,7\}$ modulo 17 and the odd layer has $\{1,4,5,8,10,12,13,16\}$. The script [search34.py](search34.py) first tests within-layer overlaps and then the two cross terms, stopping at a witness. Its search restrictions play no part in the upper bound.

## R(K₂,₆, K₂,₁₁) = 30

Here $r=5$, $b=10$ and $m=7$. Take

$$ S=\{0,7,9,10,11,12,15,16,17,20,23,27\}\subseteq\mathbb Z/29\mathbb Z. $$

The mask is 143892097. The overlaps at shifts 1 through 14 are

~~~text
5 5 5 5 5 5 5 4 5 4 5 5 5 3
~~~

There are 168 red edges. Twelve vertices have degree 11 and seventeen have degree 12. [The full pair table](receipts/pairs29.csv) gives maxima 5 and 10 over 406 pairs. The separate construction in [Lower29.lean](Lower29.lean), from [Alejandro Zarco](https://github.com/alejandrozarco/ramsey-cells/blob/8f312daba759ad8655657e44bfcd76251dc0e7ff/k2x11-k2x6-lb30/witness/witness_k2x11k2x6_n29.txt), has a red vertex of degree 14. The theorem `differentProfiles` proves this distinction directly.

## A numerical consistency check

Each ordered pair of distinct elements of $S$ contributes to precisely one nonzero difference. Hence

$$
 \sum_{d\ne0}(r-|S\cap(S+d)|)=r(n-1)-h(h-1)=m+1.
$$

[check_sums.py](check_sums.py) verifies this identity, the masks, both graph caps and single-edge mutation controls. The check is independent of the formal proof.

