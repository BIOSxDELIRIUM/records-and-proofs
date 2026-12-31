# A packing criterion and a symmetry obstruction

Set $n=r+b+2m$, $h=r+m$ and $rb=m^2+1$. The general upper theorem applies at $n+1$. We study possible examples on $n$ vertices, where $r,b\ge3$.

## A reversible matrix construction

A square packing matrix here means a symmetric zero-one matrix $M$ of order $n$, with row sum $h$ and distinct-row inner products at most $r$. The diagonal is unrestricted. A matrix gives a colouring by taking all off-diagonal ones as red edges. Blue edges are the off-diagonal zeros. The complements of the rows intersect in at most $n-2h+r=b$ positions, so both colour caps hold. Deleting the diagonal gives only red degrees $h-1,h$.

Conversely, suppose a colouring at this order has red degrees $d_i\in\{h-1,h\}$ and respects both common-neighbour caps. Complete its red adjacency matrix $A$ by setting $M_{ii}=h-d_i$. For distinct $i,j$ let $a=A_{ij}$ and let $c$ denote the red codegree. Then

$$
 (M^2)_{ij}=c+(2h-d_i-d_j)a.
$$

When $a=0$, the red cap bounds this expression by $r$. When $a=1$, the blue codegree is $n-d_i-d_j+c$, so the blue cap gives the required bound. This proves equivalence in the stated two-degree class. The proof makes no assertion that all avoiding colourings must have these degrees.

For every row $i$ the total deficit of the off-diagonal overlaps is fixed.

$$
 \sum_{j\ne i}(r-(M^2)_{ij})=r(n-1)-h(h-1)=m+1.
$$

Indeed the row sum of $M^2$ is $h^2$, its diagonal entry is $h$, and $h^2+1=rn$. These facts are checked in [Completion.lean](Completion.lean). The [general sharpness theorem](Critical.lean) accepts any such packing matrix as a lower certificate, including the cyclic sum masks in [SUMS.md](SUMS.md).

## Why ordinary circulant colourings cannot attain the upper bound

A graph on the residues modulo $n$ is circulant if edge colours are invariant under simultaneous translation of both endpoints. More generally, consider a commutative Latin square operation $\star$ with identity $o$. Each map $y\mapsto x\star y$ is a permutation and $x\star y=x$ exactly when $y=o$. Suppose the red adjacency matrix satisfies

$$ A_{x\star y,x}=A_{o,y} $$

for every pair of labels $x,y$. This is the translation rule for any finite abelian group, including cyclic groups. The proof uses no associativity.

By row permutation the graph is regular. Let its red degree be $d$. Counting two-step walks gives $d(d-1)\le r(n-1)=h^2+1-r$, hence $d\le h$. In blue, the analogous argument bounds degree by $b+m$, so $d\ge h-1$. Consequently the matrix completion applies. Its constant diagonal preserves the same translation rule. The rule is also preserved by exchanging the colours.

At least one cap is odd since a square plus one cannot be divisible by four. Select that colour as red. Put $f(x)=M_{o,x}$, and for every $d$ write

$$
 c_d=(M^2)_{o,d}=\sum_{x\star y=d} f(x)f(y),\qquad
 D_d=\sum_{x\star x=d} f(x).
$$

Indeed for each $x$ there is exactly one $y$ with $x\star y=d$, and then $M_{d,x}=f(y)$. Interchanging $x,y$ pairs the off-diagonal terms, so $c_d=D_d+2z_d$ for some integer $z_d\ge0$. Each contributing diagonal pair is counted at exactly one symbol, giving $\sum_d D_d=h$.

For every $d\ne o$, $r-c_d\ge0$ and $r$ is odd. It follows that

$$
 1\le r-c_d+D_d.
$$

Summing this inequality over the nonidentity labels and using the total deficit identity gives

$$ n-1\le (m+1)+h,\qquad b\le2. $$

This contradicts $b\ge3$. The [Latin-square identity](Latin.lean) and [circulant obstruction](Circulant.lean) are proved for all admissible parameters. The hypothesis concerns a colouring with the stated symmetry. The sum rule $i+j\in S$ can break it. Indeed both sharp examples have two different red degrees. In the order-34 graph, the edge from 0 to 1 is red while its translate from 1 to 2 is blue.

[Critical.lean](Critical.lean) states the consequence directly for subgraphs of a complete host. Under the translation rule the smaller order $r+b+2m$ already forces a red $K_{2,r+1}$ or a blue $K_{2,b+1}$.

