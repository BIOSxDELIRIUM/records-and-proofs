# Five vertices, a Moore graph, and a quadratic threshold

All graphs are finite and simple. Containment means a subgraph, with extra edges allowed. Put $R_m(n)=R(C_4,K_{m,n})$. Write $P(x)$ for the closed neighbourhood, $W(S)=\bigcup_{x\in S}P(x)$, and $d_x$ for the degree. A graph of order $M$ avoids $K_{m,n}$ in its complement precisely when every $m$-set covers at least $M-n+1$ vertices. Throughout the upper-bound arguments the graph has no four-cycle.

The accompanying Lean proofs include both the intermediate graph statements and the translation to Mathlib's graph containment relation. The last section gives the dependencies on earlier work.

## 1. Descent from five vertices to three

**Lemma.** Let $3249\le M\le3251$ and $n\in\{2973,2974\}$. If the complement avoids $K_{5,n}$, it also avoids $K_{3,n+108}$.

For each vertex $x$ let $p_x$ count the other vertices with no common neighbour with $x$. Two-step walks out of $x$ whose end differs from $x$ have distinct endpoints. Consequently

$$\sum_{u\sim x}(d_u-1)+p_x=M-1.$$

Every five vertices have total degree at least $M-n+1-5\ge271$, by the union bound for their closed neighbourhoods. For $d_x\ge5$, average this over all five-subsets of its neighbours. This gives $266d_x+5p_x\le16250$. Thus every degree is at most 61. Completing a singleton to a five-set now yields $d_x\ge271-4\cdot61=27$ and the inequality applies everywhere.

Suppose a triple $S$ leaves $L\ge n+108$ vertices uncovered. Let $W=W(S)$, so $|W|\le170$. Its three degrees sum to at least $271-2\cdot61=149$. The sum of their $p_x$ is at most $\lfloor(48750-266\cdot149)/5\rfloor=1823$.

Choose a vertex $x$ outside four sets.

* At most four vertices have degree below 49.
* There are at most 170 vertices in $W$.
* At most 1823 vertices lack a common neighbour with some member of $S$.
* At most $3\cdot61$ vertices are adjacent to a common neighbour of two members of $S$.

Their union has size at most 2180, less than $M$. For this $x$ put $d=d_x$ and $c=|P(x)\setminus W|$. Each member of $S$ has a common neighbour with $x$, and these three common neighbours are distinct and belong to $W$. Thus $c\le d-2$.

For $y\sim x$, define $B_y=N(y)\setminus(W\cup P(x))$, where $N$ denotes the open neighbourhood. The $B_y$ are disjoint since there is no four-cycle. None of the $y$ belong to $S$. The five-set $S\cup\{x,y\}$ covers exactly $|W|+c+|B_y|$. Our assumption implies $L+1\le n+c+|B_y|$. Summing over all $d$ choices gives

$$d(L+1)+c\le d(n+c)+L.$$

Using $L\ge n+108$ and $c\le d-2$ we obtain

$$(d-56)^2\ge3136-n-110.$$

The right side is 53 or 52. For $49\le d\le61$ the square is at most 49. This proves the lemma. The formal arithmetic also works through $d=63$. At 48 and 64 this last contradiction alone would fail.

[Formal argument](MooreFive.lean) · [finite arithmetic checks](check_five.py)

## 2. The converse and classification

Let $G$ be $k$-regular with girth at least five. For an $m$-set $S$ put $a_z=|N(z)\cap S|$. Then $\sum a_z=mk$. By counting ordered pairs of distinct members of $S$ with a common neighbour, and omitting adjacent pairs, we get

$$\sum_z a_z^2+\sum_{x\in S}a_x+m\le m(m+k).$$

For $z\in S$ use $3a_z+1\le a_z^2+a_z+2$. Outside $S$ use $3a_z\le a_z^2+2\mathbf1_{a_z>0}$, valid for nonnegative integers. Sum the inequalities and apply the previous display to obtain

$$2|W(S)|\ge 2m(k+1)-m^2.$$

For $k=57$, $m=5$ this guarantees at least 278 covered vertices. Thus a degree-57 Moore graph on 3250 vertices gives $R_5(2973),R_5(2974)\ge3251$. Removing one edge loses at most one covered point for any set. A graph obtained by deleting a single edge still avoids $K_{5,2974}$ in its complement.

The previous triple results in the same package give the following bounds.

* At 3251 vertices both triple conditions are impossible. See [the original upper argument](RamseyC4K3_MooreUpperTwo.lean) and [the excess-one obstruction](RamseyExcessBounds.lean).
* At 3250 vertices avoiding $K_{3,3081}$ in the complement characterizes the Moore graph condition. Avoiding $K_{3,3082}$ characterizes a Moore graph with at most one edge deleted. See [the first classification](RamseyC4K3_Sharp.lean) and [the second classification](RamseySecondGraph.lean).
* At 3249 vertices avoiding $K_{3,3081}$ in the complement implies the existence of a Moore graph via [vertex completion](RamseyC4K3_MooreMain.lean).

The lemma in Section 1 and the covering bound give both equivalences. Each of $R_5(2973)=3251$ and $R_5(2974)=3251$ is equivalent to a degree-57 Moore graph. On the same 3250 labels the two five-set conditions characterize exactly the graph itself and the graph with at most one edge deleted, respectively. If the Moore graph does not exist the two Ramsey numbers are at most 3249 and 3250, respectively.

[Cover proof](MooreCover.lean) · [two equivalences and two exact graph classes](MooreResults.lean)

For unconditional lower bounds, use a finite-field strip with 53 complete columns of length 60 over the field of order 59, one central point and $u$ points from another column. This gives $3181+u$ vertices, each with a specified set of 54 points in its closed neighbourhood. Distinct specified sets intersect in at most one point. Hence any five cover at least 260 points. With $u=51,52$ this proves $R_5(2973)\ge3233$ and $R_5(2974)\ge3234$. [The general strip lemma and these two instances](MooreLower.lean) include a proof for any number of selected vertices.

## 3. A band below the square

**Theorem.** Let $m\ge2$, $q\ge2m^2-1$, $2m^2-1\le r\le 2q$, $M=q^2+1-r$, $n=M-mq+\binom m2$. Then $R_m(n)\le M$. The upper bound requires only integer parameters.

Call a set of size $s$ *good* if it covers at most $g(s)=sq-\binom s2$ points. Suppose there is no good $m$-set. Every $m$-set has total degree at least $mq-m(m+1)/2+1$. The set $T$ of vertices with $2d_x+m<2q$ therefore has fewer than $m$ elements.

At any vertex with $d_x\ge m$, average the last degree bound over $m$-subsets of its neighbours. The two-step count from Section 1 gives

$$d_x(2q-m-3)+2p_x+2r\le2q^2.$$

It follows that $2d_x\le2q+m+2$. Indeed $2d_x\ge2q+m+3$ would give $4r\le(m+3)^2$, impossible for $r\ge2m^2-1$ and $m\ge2$. The claimed upper bound also holds for smaller degrees.

There are at least $m$ vertices of degree at most $q$. Otherwise their closed neighbourhoods together cover at most $m(q+1)<M$ points. A vertex outside would have degree at least $q+1$ and all of its neighbours would too, impossible by the two-step count. Completing any vertex to an $m$-set with $m-1$ other vertices of degree at most $q$ now gives $2d_x\ge2q+2-m(m+1)$. In particular every vertex has degree at least $m$. The displayed inequality gives

$$2p_x\le(2m+3)q\quad(x\notin T),\qquad 2p_x\le(m^2+2m+3)q\quad(x\in V).$$

**Extension step.** Maintain a good $s$-set $S$ such that twice the size of the union of the missing-common-neighbour sets of its elements is at most $s(2m+3)q+m^2q$. This holds for the empty set, for any good singleton, and for a good triangle disjoint from $T$.

For $s+2\le m$ choose $x$ outside $W(T)$, $W(S)$, all the missing-common-neighbour sets just described, and all open neighbourhoods of common neighbours of distinct pairs in $S$. Twice the total number of excluded vertices is at most

$$2mq+2sq+s(2m+3)q+m^2q+2\binom s2(q+m)<2M.$$

For the last inequality, use $s\le m-2$ and $2\binom s2\le q$. The coefficient of $q$ after bounding the last extra term by $mq$ is at most $4m^2-m-4\le2q-4$. Finally $M\ge q^2-2q+1$.

Put $d=d_x$, $W=W(S)$, $w=|W|$, $D=g(s)-w\ge0$, and $c=|P(x)\setminus W|$. Then $c\le d+1-s$. As in Section 1 consider the $d$ disjoint branches $B_y$ for neighbours of $x$. If no such $y$ gives a good $(s+2)$-set, then $2q+D\le c+2s+|B_y|$ for each $y$. Hence

$$d(2q+D)+c+w\le d(c+2s)+M.$$

Substituting $w=sq-\binom s2-D$ and the bound on $c$ gives

$$r+(d-1)D\le(d-q)^2+(d-q+1)s+\binom s2.$$

The choice of $x$ and the degree bounds give $-m\le2(d-q)\le m+2$. Therefore $4r\le(m+2)^2+2(m+3)s+2s^2\le5m^2-2m$, contradicting $r\ge2m^2-1$. Both new vertices lie outside $T$, so the maintained bound on missing neighbours is preserved.

For even $m$ start with the empty set. For odd $m$ start with any vertex of degree below $q$ if one exists. Otherwise all vertices have degree exactly $q$. Each neighbour of a vertex of degree $d$ contributes at least $q-2$ new points, so $1+d(q-1)\le M<q^2$. This excludes $d>q$. A triangle must exist, since a triangle-free regular graph would have at least $q^2+1$ vertices. Its three closed neighbourhoods cover at most $3q-3$, giving an admissible start. Repeated extension reaches $m$, a contradiction.

[Degree bounds](SharpBasics.lean) · [extension step](SharpStep.lean) · [conclusion](SharpEnd.lean)

## 4. Two matching lower constructions

**A full plane.** For a prime power $Q\ge2m^2-1$ use the theorem with $q=Q+1$ and $r=Q$. This gives
$$R_m\left(Q^2-(m-1)Q+\binom{m-1}2+1\right)=Q^2+Q+2.$$
The lower bound is the classical polarity construction of Harborth and Mengersen. The [lab's version 7 Theorem E](https://github.com/BIOSxDELIRIUM/records-and-proofs/blob/ece1ba3a16d085959b283592a153a87de4a167ae/ramsey-c4-k3n/README.md) required $Q\ge200m^3$. The [present proof](SharpE.lean) needs one vertex in general position. Averaging over its neighbours removes the need to find an entire triangular edge in general position at once.

**A plane with a subplane removed.** Let $q=r^2$ with $r$ a prime power. Use a polarity of the plane over the field of order $q$ defined over the subfield of order $r$. Delete the subfield plane. The number of surviving vertices is $q^2-r$. Any two distinct subplane points have a unique common polar point which is itself in the subplane. Consequently an exterior point's polar line meets the deleted set in at most one point. Each exterior point therefore has a row of $q$ covered points. A self-incidence is allowed in this row because the vertex belongs to its closed neighbourhood. No loops are included in the simple graph.

Distinct rows meet in at most one point. The $m$ rows of any $m$-set cover at least $mq-\binom m2$ points. Therefore
$$R_m\left(q^2-r-mq+\binom m2+1\right)\ge q^2-r+1.$$

The band theorem gives equality when $r\ge2m^2-1$. For $m=2$ and $m=3$ equality holds for every prime power $r\ge2$. The shorter upper bounds used here are the relevant ranges of Harborth and Mengersen. This package reproves them directly. For the pair case an adjacent pair with very large coverage forces a lower bound on every branch. For the triple case, at a vertex of degree $d$ the sum of any two branch sizes is at least $3q-3-d$, and the sum of any three is at least $3q-9$. The resulting degree bound below $q^2$ rules out every degree at least $q$. At $q=4$, degree seven would force a matching covering an odd neighbourhood. Once the maximum is below $q$, a vertex with two neighbours contradicts the pair-of-branches inequality, and a graph of maximum degree one cannot meet the triple coverage threshold.

[Field construction](BaerLower.lean) · [pair argument](BaerPair.lean) · [triple argument](BaerUpper.lean) · [simultaneous equalities](BaerBoth.lean)
