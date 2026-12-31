# A product condition for ordinary Ramsey numbers

Let $3\le r\le b$ and let $rb=m^2+1$ with $r,b,m$ integers and $m\ge0$. Write

$$
 N=r+b+2m+1,\quad t=m-r,\quad s=r+b-2m,\quad
 h=r+m,\quad q=b-r,\quad E=4m+5,\quad D=4m-3.
$$

Then $r\ge5$, $t\ge2$, $s\ge1$, $rs=t^2+1$, $b=r+2t+s$ and $N=4m+s+1=2h+q+1$. Indeed $r=3,4$ are excluded modulo $r$, while $r\le b$ gives $m\ge r$ and the factorization excludes $t=0,1$.

We prove

$$ R(K_{2,r+1},K_{2,b+1})\le N. $$

This concerns an arbitrary red and blue colouring of the complete graph. Edges inside the parts of the copy are unrestricted. [Paint.lean](Paint.lean) gives the Boolean-colouring statement for every host order at least $N$.

## 1. A matrix with row sum two

Suppose a counterexample on $N$ vertices exists. Each two distinct vertices have at most $r$ common red neighbours and at most $b$ common blue neighbours. For a vertex of red degree $d$ and blue degree $k=N-1-d$, the three scalar tests in [ATTRIBUTION.md](ATTRIBUTION.md) apply. Their last two inequalities force $h-1\le d\le h+1$.

For the lower side put $d=h-2-v$ and $k=h+q+2+v$. For the upper side put $d=h+2+v$ and $k=h+q-2-v$. In the violated test the left side minus the right side is respectively `lowExcess` or `highExcess` in [Parameters.lean](Parameters.lean), evaluated at $r-5,s-1,t-2,v$ or $r-5,t-2,v$. The coefficients are nonnegative and the constant terms are 74 and 44. The identities use $rs=t^2+1$.

Write $A$ for the red adjacency matrix, $k_i=h-d_i$, $M=A+\operatorname{diag}(k_i)$ and $J$ for the all-ones matrix. Put

$$
 P=(m+1)I+rJ-M^2-M,\qquad H=2M-J+I.
$$

The diagonal of $P$ is $1-k_i^2$. For distinct $i,j$, write $a=A_{ij}$ and $c=(A^2)_{ij}$. The blue codegree is $N-2-d_i-d_j+c+2a$, so

$$
 c\le\min(r,r+1-k_i-k_j-2a),\qquad
 P_{ij}=r-c-(1+k_i+k_j)a\ge0.
$$

Since $M\mathbf1=h\mathbf1$, direct multiplication gives

$$
 P\mathbf1=2\mathbf1,\quad H\mathbf1=-q\mathbf1,\quad
 PH=HP,\quad H^2=EI-4P+(s-1)J.
$$

These are [Reduction.lean](Reduction.lean). The off-diagonal entries of $H$ are signs. Its diagonal entries are $2k_i$.

## 2. Components and two coupled counts

The symmetric nonnegative integral matrix $P$ decomposes into cycles, including a double edge of order two, and paths with a loop at each endpoint. A loop counts once towards a row sum. All components have order at least two. Call the vertices with $k_i=1$ positive and those with $k_i=-1$ negative. The remaining vertices are exactly the path endpoints. In each component the non-endpoints have one sign $\sigma$. To see this, compare the two sides of $PH=HP$ on an adjacent pair of non-endpoints. The two diagonal entries of $H$ differ by at most two, or agree on a double edge. They therefore cannot be $2$ and $-2$. A block of $H$ on any two components has constant row sum because the corresponding sum vector is harmonic on the row component. The path endpoint condition or the cycle closing condition forces it to be constant. See [Components.lean](Components.lean), [Signs.lean](Signs.lean) and [Quotient.lean](Quotient.lean).

Let $a,c$ be the class sizes of the positive and negative signs. Count blue edges for the positive class, red edges for the negative one. In a given class $X$ of size $x$, let $R$ denote the common-neighbour cap of the counted colour. Thus $R=b$ or $R=r$. Its degree in the entire graph is $d=m+R+1$. The internal edge indicator is bounded by $P_{ij}$ in the class. In particular each internal degree is at most two.

Let $p$ be the number of paths with an interior vertex of this class. Each such path sends two units of $P$ from its endpoints to the class, even for order three. The total incoming mass is $2x$. Hence the ordered internal edge count $T$ obeys

$$ T+2p\le 2x. $$

This simultaneous budget matters for the small parameters. It uses [Transport.lean](Transport.lean).

For any subset of the class of size $u$, at least $(d-2)u$ edges of the counted colour leave it. For the entire class use the sharper $B=dx-2(x-p)$. For any integer $z\ge0$ the pointwise inequality $y(y-1)\ge2zy-z(z+1)$ applied to the number $y$ of links from each outside vertex gives

$$
 2zB \le R x(x-1)+z(z+1)(N-x).
$$

For a subset replace $x$ by $u$ and $B$ by $(d-2)u$. The first application excludes a proposed subset of size one more than a cap on $x$. The second gives a cap on $x+2p$, either $3x$ from $p\le x$, or a sharper bound obtained by the finite test with $z=\lfloor B/(N-x)\rfloor$.

Delete the order-two paths and write $U$ for the union of all remaining components and $\ell=|U|$. If $p_+,p_-$ are the two path counts, then

$$
 \ell=(a+2p_+)+(c+2p_-).
$$

Let $A_0,C_0$ bound $a,c$ and let $A_1,C_1$ bound $a+2p_+,c+2p_-$. Write $W=A_0+C_0$ and $L=A_1+C_1$. [Coupled.lean](Coupled.lean) gives $\ell\le L$ and, if there is no negative path with an interior vertex, $\ell\le A_1+C_0$.

## 3. Two local obstructions

Outside $U$ every vertex lies in an endpoint pair $i,j$ with $P$ block $J_2$. For a non-endpoint $x$ of a component in $U$, let $l,r'$ be its two $P$-neighbours, with multiplicity. Commutation gives

$$ H_{li}+H_{r'i}=H_{xi}+H_{xj}. $$

If $xi$ is red then at least one of $li,r'i$ is red. Thus $x$ sends at most $2r$ red edges outside $U$. Equitable row sums transfer this bound to the entire component. Every vertex in $U$ consequently has at least $t-1$ red neighbours in $U$. Count two-step red walks in $U$ from any $x\in U$, separating the walks back to $x$. This gives

$$ d_U(x)(t-2)\le r(\ell-1). \tag{1} $$

Now suppose a path with an interior vertex begins $x,y,z$. Commutation at $x$ gives $H_{yi}=H_{xj}$ and $H_{yj}=H_{xi}$. Commutation at $y$ then gives $H_{zi}=H_{yi}$. Thus $y,z$ have identical links to the entire outside set. At most $r$ of these links are red and at most $b$ are blue. Therefore $\ell\ge2m+1$. Every vertex of this path sends at most $r$ red edges outside, so $d_U(x)\ge m$ at the endpoint. If it is a negative path, any interior vertex has internal red degree at least $m+1$. See [Links.lean](Links.lean) and [Twins.lean](Twins.lean).

There is another bound whenever $U$ is nonempty. At a non-endpoint $x$ take the vector

$$ v=(P^2-2P)e_x=e_z+e_w+2e_x-2e_l-2e_{r'}, $$

where $z,w$ are the next neighbours on the two walks. Repetitions are allowed. The vector $Hv$ vanishes outside $U$ because $J_2^2=2J_2$ and $PH=HP$. In the $x$ coordinate of $H^2v$ the rank-one term cancels. The two copies of $x$ contribute $2E$, the terms for $l,r'$ are nonnegative, and the terms for $z,w$ cost at most eight each. Thus $(H^2v)_x\ge2E-16$. Conversely each dot product of two $H$ rows restricted to $U$ has absolute value at most $\ell+3$ by the diagonal bounds. The coefficient absolute sum is at most eight. Hence $2E-16\le8(\ell+3)$, giving $\ell\ge m-3$. See [Radius.lean](Radius.lean).

It follows that $U$ is empty under either of the following conditions.

* $L\le2m$ and $W+4\le m$. The identical links first rule out all paths with an interior vertex. Only cycles remain, so $\ell\le W$, contradicting the last inequality if $U$ is nonempty.
* $rL\le(m+1)(t-2)$, $r(A_1+C_0)\le m(t-2)$ and $rW<(t-1)(t-2)$. Apply (1) first to a negative path interior, then to any remaining path endpoint, and finally to a cycle.

These are exactly the two branches of `narrow` in [Parameters.lean](Parameters.lean).

## 4. The even-component trace argument

Let $Q_{ij}$ be the row sum of the $H$ block on components $i,j$, with orders $n_i,n_j$. Equitability gives

$$
 n_i Q_{ij}=n_jQ_{ji},\quad Q\mathbf1=-q\mathbf1,\quad
 (Q^2)_{ij}=D\delta_{ij}+(s-1)n_j.
$$

Off the diagonal $Q_{ij}\equiv n_j\pmod2$. Let $f$ count all order-two components. If an odd component of order $k$ occurs, $k\ge3$ and its row gives

$$ N+2(k^2-1)f\le k(D+(s-1)k+1). $$

Indeed an off-diagonal column of order $n$ contributes $n Q_{ji}^2$ to $k(Q^2)_{ii}$, at least $n$. When $n=2$, the odd integer $Q_{ji}$ is divisible by $k$ by balance and parity, giving at least $2k^2$. The diagonal term is nonnegative. When $L\le3m+2$, we have $2f\ge N-L\ge m+s-1$. On substitution the left side minus the right side is at least $m(k-1)(k-3)+2(k+1)>0$. Thus all components are even, by [Budget.lean](Budget.lean). If $U$ is empty this is automatic.

For an order-two path $i$, the diagonal $Q_{ii}$ is the sign of its single off-diagonal entry of $H$. Write $Q_{ij}=2x_j$, $Q_{ji}=2y_j$ for the other components. Then $x_j=(n_j/2)y_j$, hence $x_jy_j\equiv x_j\pmod2$. The row sum and diagonal square give

$$ D+2(s-1)-1+2q+2Q_{ii}\equiv0\pmod8. $$

All order-two paths therefore have the same diagonal sign $\varepsilon$. See [EvenRow.lean](EvenRow.lean).

The action of $H$ on $\ker P$ squares to $EI$, since that kernel is perpendicular to $\mathbf 1$. An integral basis is obtained from the recurrence $v_{i+1}=-v_{i-1}$ on each component. An even path has one free initial value with the second entry its negative. A cycle has two free values when its length is divisible by four and none otherwise. The formal proof constructs these vectors, their coordinate functionals, and the reconstruction formula in [Kernel.lean](Kernel.lean), [Wave.lean](Wave.lean) and [Basis.lean](Basis.lean).

The contribution $\tau_i$ to the trace on this kernel is as follows.

| Component | Contribution |
|---|---:|
| Order-two path | $-\varepsilon$ |
| Longer even path of sign $\sigma$ | $\sigma$ |
| Cycle of order divisible by four and sign $\sigma$ | $2\sigma$ |
| Other cycle | $0$ |

For the longer path, commutation gives first row $0,-\sigma,\sigma,\ldots,\sigma$ within the path. This follows first on the next two vertices by comparing the endpoint and its neighbour. The second row is already prescribed beyond its neighbours by the common sign, and the same commutation equation propagates the first row. See [PathRow.lean](PathRow.lean). For a cycle, take the two basis vectors marked at the first and last vertices. At the marked coordinate its neighbours have value zero, so the sign rule on non-neighbours gives diagonal contribution $\sigma$ each time. [FinalTrace.lean](FinalTrace.lean) verifies these computations.

Write $T$ for the total number of paths, $x_\varepsilon$ for the corresponding class size and $p_\varepsilon$ for its number of nontrivial paths. Component by component the table implies

$$ 2\left(T+\varepsilon\sum_i\tau_i\right)\le x_\varepsilon+2p_\varepsilon. $$

For example a longer path of the chosen sign contributes four to the left and at least two interior vertices and the path charge on the right. A cycle of the chosen sign with nonzero trace contributes four on the left and at least four vertices on the right.

If $E$ is a nonsquare, the trace on $\ker P$ vanishes. Over the rationals this follows from the irreducibility of $X^2-E$, or directly by eliminating a two-dimensional invariant subspace at each step, as in [IntTrace.lean](IntTrace.lean). Thus the above inequality contradicts $W+K_\varepsilon<N$, where $K_+=A_1$ and $K_-=C_1$, since $2T=N-a-c$.

If $U$ is empty, no exception for square $E$ is needed. For nonsquare $E$ the trace is the nonzero number $-\varepsilon N/2$. Otherwise $D=E-8$ is a nonsquare, since two squares eight apart would have to be 1 and 9. Factoring out the constant line in $Q$ leaves an operator whose square is $DI$. Thus $\operatorname{tr}Q=-q$, by [Rank.lean](Rank.lean). But every component is an order-two path, giving $\operatorname{tr}Q=\varepsilon N/2$. Equality forces $s=4r+1$ and $t^2=4r^2+r-1$, strictly between $(2r)^2$ and $(2r+1)^2$. This proves the contradiction in all branches.

## 5. Uniform coverage

For $m\ge130$ use the same integer $z=\lfloor m/10\rfloor$ in both classes. With $R=b$ or $R=r$, take

$$ X_0=\left\lfloor\frac{z(m+R)}{R}\right\rfloor,\qquad X_1=3X_0. $$

To check the subset obstruction write $u=X_0+1$ and $Ru=z(m+R)+v$ with $0<v\le R$. Multiplying the excess $2zu(m+R-1)-Ru(u-1)-z(z+1)(N-u)$ by $R$ and using $RN=(m+R)^2+R+1$ gives

$$ z(m+R)(z^2-z-m)-z(z+1)(R+1)+v(R-v)+vz(z-1). $$

This is positive because $z^2\ge m+2z+2$. Moreover $mrW\le z(m+r)^2$ since $m^2<rb$. If $m\le4r$, then $4(m+r)^2\le25mr$, so $40W\le25m$. This gives the first obstruction in Section 3 with $L=3W$. If $m\ge4r$, then $16(m+r)^2\le25m^2$, giving $160rW\le25m^2$. Since $10(t-2)\ge7m$, we have $3rW<(t-1)(t-2)$. This gives the second obstruction. [Linear.lean](Linear.lean) proves the arithmetic for unbounded $m$.

For $m<130$, [Sweep.lean](Sweep.lean) checks every $t\ge2$, $r\ge3$, $r+t<130$ with $r\mid t^2+1$. The 169 admissible pairs use the coefficients in [Early.lean](Early.lean). Every required inequality and the coverage of this triangle are verified inside Lean. Of these pairs 57 use the first obstruction and 83 the second. The other 29 use $L\le3m+2$ and either odd $N$ or the kernel trace argument. A simultaneous class and path estimate is needed for 22 of the 169 proposed certificates. The displayed coefficient choices are sufficient and need not be optimal.

[Product.lean](Product.lean) combines the proofs and recovers the original product variables. In particular there is no bound on $m/r$, no lower threshold on $m$ beyond what is forced by the hypotheses, and no square exception.

## 6. Lower endpoints

The independent [sum construction](SUMS.md) proves sharpness at both $(r,b)=(5,10)$ and $(5,13)$. In particular, the second pair does not require solving a 34-vertex exclusion problem.
