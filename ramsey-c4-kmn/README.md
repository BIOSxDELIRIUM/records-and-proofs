# Proofs of Theorems F, G, H and I

This page contains Sections 8, 9 and 10 of the paper [Ramsey numbers of the four-cycle versus complete bipartite graphs](../ramsey-c4-k3n/README.md). The references are listed there. All four theorems are also proved in Lean; Section 11 of the paper has the formal statements and the names of the files. As in the paper, $p=\lceil\sqrt n\rceil$ and $s=n-(p-1)^2$.

**Theorem F.** Let $n\ge17$ and let $p$ and $s$ be as above. (a) If $s\le p-1$, then $R(C_4,K_{4,n})\le n+4p$. (b) If $s\ge p$ and $n\ge1025$, then $R(C_4,K_{4,n})\le n+4p+2$.

Part (b) is sharp for $s=p+1$ when $p+1$ is a prime power, by Theorem D. Part (a) is sharp for $n=27$: any four vertices of the Hoffman–Singleton graph have at most 26 common non-neighbours, so $R(C_4,K_{4,27})\ge51=27+4\cdot6$ and therefore $R(C_4,K_{4,27})=51$.

For fixed $m$ and $n\to\infty$ the upper bound of [HM96, Theorem 4] is $n+m\sqrt n+\frac{m^2+3}2+o(1)$. For books [DLLP25, Remark 1] gives $n+m\lfloor\sqrt n\rfloor+\frac{m^2+9m}4$, which also holds for $K_{m,n}$. The right constant is linear in $m$:

**Theorem G.** Let $m\ge2$ and $\varepsilon>0$, and let $\delta_m=0$ for even $m$ and $\delta_m=\frac12$ for odd $m$. If $n$ is large enough (depending on $m$ and $\varepsilon$), then

$$R(C_4,K_{m,n})\le n+m\sqrt n+m+\delta_m+\varepsilon.$$

For every $m$ there are infinitely many $n$ with $R(C_4,K_{m,n})\ge n+m\sqrt n+m-\varepsilon$. So for even $m$

$$\limsup_{n\to\infty}\bigl(R(C_4,K_{m,n})-n-m\sqrt n\bigr)=m.$$

## 8. $K_{4,n}$: proof of Theorem F

$N(v)$, $N[v]=N(v)\cup\lbrace v\rbrace$, $N[T]=\bigcup_{t\in T}N[t]$, $d(v)=\deg(v)$. In a graph without $C_4$ two different vertices have at most one common neighbour, and the neighbours of a vertex induce a matching. $F(v)$ is the set of the vertices outside $N[v]$ that have no common neighbour with $v$, and $f(v)=|F(v)|$.

**Preparations.** Let $q=p+1$. Let $G$ be a graph without $C_4$ on $N$ vertices, $v$ a vertex of degree $d$ with neighbours $u_1,\dots,u_d$. Let $r_i=r_v(u_i)=|N(u_i)\setminus N[v]|$, and let $m_i=1$ if the edge $vu_i$ is in a triangle and $m_i=0$ if not. Then

$$d(u_i)=1+m_i+r_i,\qquad f(v)+\sum_ir_i=N-1-d.\qquad(\mathrm{F1})$$

$N[\lbrace v,u_i\rbrace]$ has $d+1+r_i$ elements. $N[\lbrace v,u_i,u_j,u_k\rbrace]$ has $d+1+r_i+r_j+r_k$ elements, and four neighbours $u_i$ of $v$ cover at most $9+\sum r_i$ vertices (sum over the four). If every four vertices cover at least $h$ vertices, then

$$r_i+r_j+r_k\ge h-1-d,\qquad r_i+r_j+r_k+r_l\ge h-9.\qquad(\mathrm{F2})$$

If any $k$ of $d\ge k$ numbers have sum at least $S$, then all $d$ numbers have sum at least $dS/k$.

### Proof of (a)

Let $1\le s\le p-1=q-2$ and $q\ge6$, and suppose that $G$ is a graph on $N=n+4p=q^2+s$ vertices without $C_4$ and without $K_{4,n}$ in its complement. Then every four vertices cover at least $h=N-n+1=4q-3$ vertices.

**Step 1: all degrees are at most $q$.** By (F1) $\sum r_i\le q^2+s-1-d\le q^2+q-3-d$.

* $d=q+1$. Any three $r_i$ have sum at least $3q-5$. So the third smallest is at least $q-1$, and $\sum r_i\ge(3q-5)+(q-2)(q-1)=q^2-3$. But $\sum r_i\le q^2-4$.
* $d=q+2$. Any three have sum at least $3q-6$, so $\sum r_i\ge(q+2)(q-2)=q^2-4$. But $\sum r_i\le q^2-5$.
* $q+3\le d\le3q-4$. Then $\frac d3(4q-4-d)\le q^2+q-3-d$, that is, $d(4q-1-d)\le3q^2+3q-9$. But $(d-q-3)(3q-4-d)\ge0$ gives $d(4q-1-d)\ge(q+3)(3q-4)=3q^2+5q-12$, which is larger.
* $d\ge3q-3$. Any four have sum at least $4q-12$. So $\frac d4(4q-12)\le q^2+q-3-d$, that is, $d(q-2)\le q^2+q-3$. But $(3q-3)(q-2)=3q^2-9q+6$ is larger.

**Step 2: no vertex has degree at most 2.** Let $d(v)\le2$. If some $x\ne v$ has two neighbours $y,z\ne v$, then $N[\lbrace x,y,z\rbrace]$ has $1+d(x)+r_x(y)+r_x(z)\le1+q+2(q-1)=3q-1$ elements, and $\lbrace v,x,y,z\rbrace$ covers at most $3q+2<4q-3$ vertices. If there is no such $x$, then all degrees are at most 2 and every four vertices cover at most $12<4q-3$ vertices. Both are impossible.

**Step 3: there are no triangles, and all degrees are $q$ or $q-1$.** By Step 1 $r_i=d(u_i)-1-m_i\le q-1$. Let $d(v)=q$. Any three $r_i$ have sum at least $3q-4$, so $r_i=q-1$ for all $i$ except at most one, for which $r_i=q-2$. If $m_i=1$, then $r_i\le q-2$, and the same holds for the third vertex of the triangle, so there would be two exceptions. So $m_i=0$ for all $i$, and all neighbours of $v$ have degree $q$ except at most one, which has degree $q-1$. Let $3\le d(v)\le q-1$. Any three $r_i$ have sum at least $4q-4-d\ge3q-3$. So $d=q-1$, all $r_i=q-1$, $m_i=0$, and all neighbours have degree $q$.

In particular there is an edge $xy$ with $d(x)=d(y)=q$. By (F1) $f(x)\le q^2+s-1-q-(q(q-1)-1)=s$, and in the same way $f(y)\le s$.

**Step 4: the end.** Let $S=N[x]\cup N[y]\cup F(x)\cup F(y)$. Suppose that $zw$ is an edge with $z,w\notin S$. Then each of $x,y$ has a common neighbour with each of $z,w$. These four are different, since $x,y$ have no common neighbour and $z,w$ have none. $|N[x]\cup N[y]|=2q$ and $|N[z]\cup N[w]|\le2q$. So $\lbrace x,y,z,w\rbrace$ covers at most $4q-4$ vertices, a contradiction. So there is no edge outside $S$. The at least $q^2+s-2q-2s=q^2-2q-s$ vertices outside $S$ have at least $q-1$ neighbours each by Step 3, all in $S$. On the other side, $x$ and $y$ have no neighbour outside $S$, the $2q-2$ other vertices of $N[x]\cup N[y]$ have at most $q-1$, and the at most $2s$ vertices of $F(x)\cup F(y)$ at most $q$. So

$$(q^2-2q-s)(q-1)\le(2q-2)(q-1)+2sq,\quad\text{that is,}\quad(q^2-4q+2-s)(q-1)\le2sq.$$

Since $s\le q-2$, the left side is at least $(q^2-5q+4)(q-1)=(q-1)^2(q-4)\ge2(q-1)^2>2q(q-2)$, and the right side is at most $2q(q-2)$. This is a contradiction. ∎

### Proof of (b)

Let $p\le s\le2p-1$ and $q=p+1\ge34$. Suppose that $G$ is a graph on $N=n+4p+2=q^2+2+s$ vertices without $C_4$ and without $K_{4,n}$ in its complement. Put $a=s-q$. Then $N=q^2+q+2+a$ with $-1\le a\le q-3$, and every four vertices cover at least $h=N-n+1=4q-1$ vertices.

**Step 1: all degrees are at most $q+1$.** By (F1) $\sum r_i\le q^2+q+1+a-d\le q^2+2q-2-d$.

* $d=q+2$. Any three have sum at least $3q-4$. So the third smallest is at least $q-1$, and $\sum r_i\ge(3q-4)+(q-1)^2=q^2+q-3$. But $\sum r_i\le q^2+q-4$.
* $q+3\le d\le3q-2$. Then $\frac d3(4q-2-d)\le q^2+2q-2-d$, that is, $d(4q+1-d)\le3q^2+6q-6$. But $(d-q-3)(3q-2-d)\ge0$ gives $d(4q+1-d)\ge(q+3)(3q-2)=3q^2+7q-6$.
* $d\ge3q-1$. Then $\frac d4(4q-10)\le q^2+2q-2-d$, that is, $d(4q-6)\le4q^2+8q-8$. But $(3q-1)(4q-6)$ is larger.

So $r_i\le d(u_i)-1\le q$ for all $i$. Write $r_i=q-1+\varepsilon_i$, $\varepsilon_i\le1$. By (F2) any three neighbours satisfy

$$\varepsilon_i+\varepsilon_j+\varepsilon_k\ge q+1-d(v).\qquad(\mathrm{F3})$$

**Step 2: no vertex has degree at most 2.** Let $d(v)\le2$. If some $x\ne v$ has two neighbours $y,z\ne v$, then $\lbrace v,x,y,z\rbrace$ covers at most $3+1+(q+1)+2q=3q+5<4q-1$ vertices. If not, all degrees are at most 2 and four vertices cover at most 12.

**Step 3: usable edges.** Call an edge $vu$ *usable* if $|N[v]\cup N[u]|\le2q+1$ and *very good* if $|N[v]\cup N[u]|\le2q$. Since $|N[v]\cup N[u_i]|=d(v)+q+\varepsilon_i$, all edges at a vertex of degree at most $q$ are usable, and at a vertex $v$ of degree $q+1$ the edge $vu_i$ is usable if $\varepsilon_i\le0$ and very good if $\varepsilon_i\le-1$. Let $d(v)=q+1$. By (F1) $f(v)+\sum\varepsilon_i=a+1\le q-2$. By (F3) either all $\varepsilon_i\in\lbrace 0,1\rbrace$, or some $\varepsilon_i\le-1$. In the second case we call $v$ *exceptional*. Then by (F3) at most one other $\varepsilon_j$ is $\le0$, the remaining at least $q-1$ are 1, and the sum of all is at least $q-2$ by (F3) applied to the two smallest and one more. So $f(v)=0$ and $a=q-3$. If $v$ is not exceptional, then the number of usable edges at $v$ is

$$q+1-\sum\varepsilon_i=q-a+f(v)\ge3.\qquad(\mathrm{F4})$$

**Step 4: there are no exceptional vertices.** Let $v$ be exceptional, $vu$ a very good edge, and let $b$ be the common neighbour of $v$ and $u$ if there is one. We have $a=q-3$ and $N=q^2+2q-1$. By Step 3 $r_v(u)\ge q-3$ (by (F3) $\varepsilon\ge-2$), so $q-2\le d(u)\le q$. By (F3) for $u$, $\sum r_u\ge\frac{d(u)}3(4q-2-d(u))$, and (F1) gives $f(u)\le3q$. Let $S=N[v]\cup N[u]\cup F(u)\cup N[b]$. Then $|S|\le2q+3q+q+2\lt N$. Let $x\notin S$. Since $F(v)=\varnothing$, $x$ has common neighbours $x_v$ with $v$ and $x_u$ with $u$, and $x_v\ne x_u$ since $x$ is not adjacent to $b$. So $N[\lbrace v,u\rbrace]$ and $N[x]$ have the two different elements $x_v,x_u$ in common.

* If $x$ is exceptional, let $xy$ be a very good edge. Then $\lbrace v,u,x,y\rbrace$ covers at most $2q+2q-2$ vertices, a contradiction.
* If not, there are at least three usable edges at $x$ (by (F4), or since $d(x)\ge3$). So there is a usable edge $xy$ such that $y\ne x_v$ and $y$ is not adjacent to $x_v$. Then $y\notin N[v]$, and $y$ has a common neighbour $y_v$ with $v$. We have $y_v\ne x_v$. Also $y_v\ne x_u$, since otherwise $x_u$ is adjacent to $v$ and $u$, so $x_u=b$ and $x$ is adjacent to $b$. So $x_v,x_u,y_v$ are three different elements of $N[\lbrace v,u\rbrace]\cap N[\lbrace x,y\rbrace]$, and $\lbrace v,u,x,y\rbrace$ covers at most $2q+(2q+1)-3=4q-2$ vertices, a contradiction.

**Step 5: all degrees are $q$ or $q+1$.** Let $d(v)=q+1$. All $\varepsilon_i\in\lbrace 0,1\rbrace$, so all neighbours of $v$ have degree at least $q$. Let $3\le d(v)\le q-1$. By (F3) any three $\varepsilon_i$ have sum at least 2, so some neighbour $u$ has $\varepsilon=1$ and degree $q+1$. But then its neighbour $v$ has degree at least $q$, a contradiction. With Step 2 the claim follows. We note two consequences.

* A vertex $w$ of degree $q$ is in no triangle. Let $wa'b'$ be a triangle. If $d(a')=q+1$, then $r_{a'}(w)=q-2$, and $a'$ would be exceptional. If $d(a')=d(b')=q$, then $\varepsilon=-1$ for $a'$ and for $b'$ as neighbours of $w$, which contradicts (F3).
* $f(v)\le q$ for all $v$. If $d(v)=q+1$, then $f(v)\le a+1$. If $d(v)=q$, then by (F3) the two smallest $\varepsilon_i$ have sum at least 0 and the other $q-2$ are equal to 1, so $\sum r_i\ge q(q-1)+q-2$ and $f(v)\le a+3$ by (F1).

**Step 6: two random usable edges.** Let $\mathrm{us}(v)$ be the number of usable edges at $v$. By (F4) and Step 3 $\mathrm{us}(v)\ge3$ for all $v$. Choose a vertex $z$ uniformly at random, and then a usable edge $zw$ at $z$ uniformly at random. Let $b$ be the common neighbour of $z$ and $w$, if there is one. Choose $x$, $y$, $c$ in the same way, independently of $z,w,b$. Consider the events

1. $x\in N[z]\cup F(z)$, or $x\in N[w]\cup F(w)$, or $x\in N[b]$;
2. $y\in N[z]\cup F(z)$, or $c\in N[z]$;
3. $y\in F(w)$;
4. $y\in N[w]$, or $y\in N[b]$, or $c\in N[w]$.

Suppose that none of them happens. Then $x,y,z,w$ are different, and each of $x,y$ has a common neighbour with each of $z,w$. These four are different: a common neighbour of $z,w$ and one of $x,y$ is $b$, which is excluded by 1 and 4, and a common neighbour of $x,y$ and one of $z,w$ is $c$, which is excluded by 2 and 4. So $\lbrace x,y,z,w\rbrace$ covers at most $2(2q+1)-4=4q-2$ vertices, a contradiction. So the probabilities of the events have sum at least 1. We show that the sum is less than 1.

Let $\pi(u)$ be the probability of $w=u$. Then $\pi(u)=\frac1N\sum\frac1{\mathrm{us}(z)}$ over the usable edges $zu$ at $u$. So $\pi(u)\le\frac{q+1}{3N}$, and with $|\pi|^2=\sum\pi(u)^2$ we have $|\pi|^2\le\frac{q+1}{3N}<\frac1{3q}$, because $N\ge q^2+q+1$. The probability of $b=u$ is at most $\pi(u)$: if $z,w,u$ is a triangle, then $d(z)=q+1$, $d(u)=q+1$ by Step 5, so $r_z(u)=q-1$ and $zu$ is usable, and $z$ and $u$ determine $w$.

*Event 1.* $x$ is uniform and independent of $z,w,b$. The sets have at most $2q+1$, $2q+1$ and $q+2$ elements. *Event 2.* $y\in N[z]\cup F(z)$ means $z\in N[y]\cup F(y)$, $c\in N[z]$ means $z\in N[c]$, and $z$ is uniform and independent of $y,c$. So events 1 and 2 have probability at most $\frac{3(2q+1)+2(q+2)}N=\frac{8q+7}N$ together.

*Event 4.* Let $A$ be the adjacency matrix. Two different vertices have at most one common neighbour, so $|A\pi|^2=\pi^TA^2\pi\le(q+1)|\pi|^2+(1-|\pi|^2)\le1+q|\pi|^2\le\frac43$. The probability of $y\in N[w]$ is $\pi^T(I+A)\pi\le|\pi|^2+|\pi||A\pi|\le\frac{q+1}{3N}+\frac2{3\sqrt q}$. The other two parts have at most the same bound. Together at most $\frac{q+1}N+\frac2{\sqrt q}$.

*Event 3.* Let $M$ be the matrix with $M_{uu'}=1$ if $u'\in F(u)$ and 0 otherwise. For $u\ne u'$ we have $M_{uu'}\le1-(A^2)_{uu'}$. So

$$\pi^TM\pi\le1-|\pi|^2-\bigl(|A\pi|^2-\textstyle\sum_ud(u)\pi(u)^2\bigr)\le1+q|\pi|^2-|A\pi|^2.$$

By Cauchy's inequality $|A\pi|^2\ge\frac1N\bigl(\sum_ud(u)\pi(u)\bigr)^2\ge\frac{q^2}N$. So the probability of $y\in F(w)$ is at most $\frac13+\frac{N-q^2}N\le\frac13+\frac{2q-1}N$.

The sum is at most

$$\frac13+\frac2{\sqrt q}+\frac{(8q+7)+(q+1)+(2q-1)}N\le\frac13+\frac2{\sqrt q}+\frac{11q+7}{q^2+q+1}<1\qquad\text{for }q\ge34.$$

This contradiction proves (b). ∎

## 9. The constant term for every $m$: proof of Theorem G

We use $N(v)$, $N[v]$ and $N[T]$ as in Section 6, and $d(v)=\deg(v)$.

**Lower bound.** Let $q$ be a prime power and $n=q^2-(m-1)q+\binom{m-1}2+1$. By [HM96, (21)] $R(C_4,K_{m,n})\ge q^2+q+2=n+m(q+1)-\binom m2$. Since $n=(q-\frac{m-1}2)^2+\frac{m^2-4m+7}4$, we have $m\sqrt n=mq-\frac{m(m-1)}2+O(1/q)$, and the right side is $n+m\sqrt n+m-O(1/q)$.

**Upper bound.** It is enough to prove the following statement.

**(G0)** Let $m\ge2$, $\varepsilon>0$ and let $N$ be large enough. Every $C_4$-free graph $G$ on $N$ vertices has a set $T$ of $m$ vertices with $|N[T]|\le m\sqrt N-\frac{m^2}2+m+\delta_m+\varepsilon$.

(G0) implies the theorem. Let $N=R(C_4,K_{m,n})-1$, and let $G$ be a graph on $N$ vertices without $C_4$ and without $K_{m,n}$ in its complement. Then $|N[T]|\ge N-n+1$ for all $m$-sets $T$. So (G0) with $\varepsilon/2$ gives $N+1\le n+m\sqrt N-\frac{m^2}2+m+\delta_m+\frac\varepsilon2$. This implies first $N-n\le m\sqrt N+O(1)$, then $\sqrt N-\sqrt n=\frac{N-n}{\sqrt N+\sqrt n}\le\frac m2+o(1)$, and then $R(C_4,K_{m,n})=N+1\le n+m\sqrt n+m+\delta_m+\frac\varepsilon2+o(1)$, which is at most $n+m\sqrt n+m+\delta_m+\varepsilon$ for large $n$.

### Proof of (G0)

Suppose that $|N[T]|>m\sqrt N-\frac{m^2}2+m+\delta_m+\varepsilon$ for all $m$-sets $T$. We write $O(\cdot)$ and $o(\cdot)$ for $N\to\infty$ with $m,\varepsilon$ fixed. Let $\bar d$ be the average degree and $|E|=\frac12N\bar d$ the number of edges.

**Step 1: all degrees are $\sqrt N+O(1)$.** Counting pairs with a common neighbour gives $\sum_vd(v)(d(v)-1)\le N(N-1)$. So $\bar d(\bar d-1)\le N-1$ and

$$\bar d\le\sqrt N+\tfrac12.\qquad(\mathrm{G1})$$

Also at least $m$ vertices have degree at most $\sqrt N+1$, if $N$ is large. Let $v$ be any vertex and $T$ consist of $v$ and $m-1$ other vertices of degree at most $\sqrt N+1$. Then $m\sqrt N-O(1)\le|N[T]|\le d(v)+1+(m-1)(\sqrt N+2)$, so $d(v)\ge\sqrt N-O(1)$. For the upper bound, every vertex other than $v$ is adjacent to at most one neighbour of $v$. So $\sum_{u\in N(v)}(d(u)-1)\le N-1$ and $d(v)(\sqrt N-O(1))\le N$, which gives $d(v)\le\sqrt N+O(1)$.

**Step 2: general position.** Let $F(v)$ be the set of the vertices that are not in $N[v]$ and have no common neighbour with $v$. The vertices at distance 2 from $v$ are at least $\sum_{u\in N(v)}(d(u)-2)\ge N-O(\sqrt N)$ many. So $|F(v)|=O(\sqrt N)$ for all $v$. Say that two disjoint sets $A,B$ of vertices are in general position if every $a\in A$ and $b\in B$ are not adjacent and have a common neighbour $p_{ab}$, and all these $|A||B|$ common neighbours are different. Then

$$|N[A]\cap N[B]|\ge|A||B|.\qquad(\mathrm{G2})$$

Let $c>0$ be fixed. If a set of at least $cN$ vertices, or of at least $cN^{3/2}$ edges, or of at least $cN^{3/2}$ triangles is given and $S$ is a set of at most $m$ vertices, then for large $N$ one member of the given set is in general position to $S$. For a member $X$ (one, two or three vertices) this can fail only if

* an element of $X$ is in $N[s]\cup F(s)$ for some $s\in S$, or it is adjacent to a common neighbour of two elements of $S$; there are $O(\sqrt N)$ such vertices, and each is in $O(\sqrt N)$ edges and in $O(\sqrt N)$ triangles;
* two elements of $X$ have a common neighbour that is adjacent to some $s\in S$; this common neighbour is one of $O(\sqrt N)$ vertices, each of them is the common neighbour of the ends of $O(\sqrt N)$ edges, and an edge is in at most one triangle.

So it fails for $O(\sqrt N)$ vertices, $O(N)$ edges and $O(N)$ triangles.

By (G2), if $X_1,\dots,X_r$ are chosen one after the other, each in general position to the union of the previous ones, then

$$|N[X_1\cup\dots\cup X_r]|\le\sum_i|N[X_i]|-\sum_{i\lt j}|X_i||X_j|.\qquad(\mathrm{G3})$$

(The new set $N[X_i]$ meets the union of the previous sets $N[X_j]$ in at least $\sum_{j\lt i}|X_i||X_j|$ vertices.)

**Step 3: edges inside a set.** Let $L$ be a set of $\lambda N$ vertices. Then the number of edges inside $L$ is $e(L)=\frac12\lambda^2N^{3/2}+o(N^{3/2})$, uniformly in $L$. Indeed let $a(x)=|N(x)\cap L|$. Then $\sum_xa(x)=\sum_{y\in L}d(y)=\lambda N^{3/2}+O(N)$, and $\sum_xa(x)^2$ is the number of triples $(x,y,y')$ with $y,y'\in L\cap N(x)$, at most $|L|^2+\sum_{y\in L}d(y)=\lambda^2N^2+O(N^{3/2})$. So $\sum_x(a(x)-\lambda\sqrt N)^2=O(N^{3/2})$. By Cauchy's inequality $\sum_{x\in L}|a(x)-\lambda\sqrt N|=O(N^{5/4})$, and $2e(L)=\sum_{x\in L}a(x)=\lambda^2N^{3/2}+O(N^{5/4})$.

**Step 4: triangles and the average degree.** Let $\theta|E|$ be the number of edges that are in a triangle. If $P$ is the number of pairs of vertices without a common neighbour, then $P\ge(1-\theta)|E|$ and $\sum_vd(v)(d(v)-1)=N(N-1)-2P$. So $N\bar d^2\le\sum_vd(v)^2\le N(N-1)+2\theta|E|=N(N-1)+\theta N\bar d$ and

$$\bar d\le\sqrt N+\tfrac\theta2.\qquad(\mathrm{G4})$$

**Step 5: light edges.** For an edge $xy$ let $w(xy)=|N[x]\cup N[y]|$. This is $d(x)+d(y)-\tau(xy)$, where $\tau(xy)=1$ if $xy$ is in a triangle and $\tau(xy)=0$ if not. Claim: for every $\eta>0$ there is $c>0$ such that for large $N$ at least $cN^{3/2}$ edges satisfy $w(xy)\le2\sqrt N+\eta$.

Suppose that there are fewer than $cN^{3/2}$ such edges, and let $W$ be the smallest integer larger than $2\sqrt N+\eta$. In the following $\kappa_1,\kappa_2,\dots$ are positive numbers that tend to $0$ with $c$ (for fixed $m,\varepsilon,\eta$) as soon as $N$ is large enough for $c$. Let $L$ be the set of the vertices with $d(v)\lt W/2$. Every edge inside $L$ has $w\lt W$. So Step 3 gives $|L|\le\kappa_1N$. The other vertices have degree at least $D=\lceil W/2\rceil$. Let $\Phi$ be the set of the vertices of degree $D$, and let $\psi N$ be the number of vertices of degree at least $D+1$. By Step 1

$$\bar d\ge D+\psi-\kappa_2.$$

If $W$ is odd, then $D=\frac{W+1}2>\sqrt N+\frac12+\frac\eta2$, and this contradicts (G1) if $c$ is small. Let $W$ be even. Then $D=\frac W2>\sqrt N+\frac\eta2$. An edge inside $\Phi$ that is in a triangle has $w=2D-1\lt W$. So there are fewer than $cN^{3/2}$ of them, and by Step 3

$$\theta\le1-(1-\psi)^2+\kappa_3\le2\psi-\psi^2+\kappa_3.$$

Now (G4) gives $\sqrt N+\frac\eta2+\psi-\kappa_2<\bar d\le\sqrt N+\psi-\frac{\psi^2}2+\frac{\kappa_3}2$, so $\frac\eta2+\frac{\psi^2}2<\kappa_2+\frac{\kappa_3}2$. This is a contradiction if $c$ is small.

**Step 6: even $m$.** Let $\eta=\frac{2\varepsilon}m$. By Steps 2 and 5 we can choose $\frac m2$ edges with $w\le2\sqrt N+\eta$ one after the other, each in general position to the previous ones. By (G3) the set $T$ of their ends satisfies

$$|N[T]|\le\tfrac m2(2\sqrt N+\eta)-4\binom{m/2}2=m\sqrt N-\tfrac{m^2}2+m+\varepsilon,$$

a contradiction.

**Step 7: one or three vertices.** Claim: for every $\eta>0$ there is $c>0$ such that for large $N$ (i) at least $cN$ vertices have $d(v)\le\sqrt N+\eta$, or (ii) at least $cN^{3/2}$ triangles $xyz$ have $d(x)+d(y)+d(z)\le3\sqrt N+2+\eta$.

Suppose that both fail. Let $D$ be the smallest integer larger than $\sqrt N+\eta$ and $\rho=D-\sqrt N>\eta$. All but $cN$ vertices have degree at least $D$. Let $j(v)=\max(0,d(v)-D)$ and $J=\frac1N\sum_vj(v)$. Then $\bar d\ge D+J-\kappa_1$, and (G4) gives

$$\theta\ge2\rho+2J-\kappa_2,\qquad\text{so}\quad\rho+J\le\tfrac12+\kappa_2.\qquad(\mathrm{G5})$$

Every edge in a triangle is in exactly one triangle. So the number of triangles is $\frac\theta3|E|$. All but $\kappa_3N^{3/2}$ triangles have three vertices of degree at least $D$ and $d(x)+d(y)+d(z)>3\sqrt N+2+\eta$, that is, $j(x)+j(y)+j(z)>2+\eta-3\rho$. A vertex $v$ is in at most $\frac12d(v)$ triangles, so the sum of $j(x)+j(y)+j(z)$ over all triangles is at most $\frac12(\sqrt N+O(1))NJ$, that is, at most $(J+\kappa_4)|E|$.

* Let $\rho\le\frac13$. Then $2+\eta-3\rho>1$, so $j(x)+j(y)+j(z)\ge2$ for all but $\kappa_3N^{3/2}$ triangles. Hence $\frac23\theta\le J+\kappa_5$ and $\theta\le\frac32J+\kappa_6$. With (G5) $2\rho+\frac12J\le\kappa_7$, which contradicts $\rho>\eta$ if $c$ is small.
* Let $\rho>\frac13$. By (G5) $\rho\le\frac12+\kappa_2$, so $2+\eta-3\rho>0$ if $c$ is small, and $j(x)+j(y)+j(z)\ge1$ for all but $\kappa_3N^{3/2}$ triangles. Hence $\frac13\theta\le J+\kappa_5$ and $\theta\le3J+\kappa_6$. With (G5) $J\ge2\rho-\kappa_7$, so $\rho+J\ge3\rho-\kappa_7>1-\kappa_7$. This contradicts (G5) if $c$ is small.

**Step 8: odd $m$.** Let $m=2k+1\ge3$ and $\eta=\frac\varepsilon{m}$. If (i) holds, choose $k$ edges with $w\le2\sqrt N+\eta$ and one vertex with $d\le\sqrt N+\eta$ in general position. By (G3)

$$|N[T]|\le k(2\sqrt N+\eta)+\sqrt N+\eta+1-4\binom k2-2k\le m\sqrt N+1-2k^2+\varepsilon.$$

If (ii) holds, choose $k-1$ edges with $w\le2\sqrt N+\eta$ and one triangle $xyz$ from (ii) in general position. As $|N[\lbrace x,y,z\rbrace]|=d(x)+d(y)+d(z)-3\le3\sqrt N-1+\eta$, (G3) gives

$$|N[T]|\le(k-1)(2\sqrt N+\eta)+3\sqrt N-1+\eta-4\binom{k-1}2-6(k-1)\le m\sqrt N+1-2k^2+\varepsilon.$$

In both cases $1-2k^2=1-\frac{(m-1)^2}2=-\frac{m^2}2+m+\frac12$, a contradiction. ∎

## 10. Joins: proofs of Theorems H and I

For a graph $F$ on $m$ vertices, $F\vee nK_1$ consists of $F$ and $n$ further independent vertices, each adjacent to all vertices of $F$. $N[v]$ is the closed neighbourhood of $v$ and $N[T]$ the union of the $N[t]$, $t\in T$.

**Theorem H.** Let $m\ge2$ and $q\ge1000m^4$ be integers and $n=q^2-(m-1)q+\binom{m-1}2+1$. Let $F$ be a graph on $m$ vertices whose complement contains a perfect matching, if $m$ is even, or a triangle and a perfect matching of the other $m-3$ vertices, if $m$ is odd. Every graph on $q^2+q+2$ vertices contains a $C_4$ or has $F\vee nK_1$ in its complement. If $q$ is a prime power, then $R(C_4,F\vee nK_1)=q^2+q+2$.

**Theorem I.** Let $F$ be a graph on $m\ge1$ vertices, and let $\nu$ be the largest number of edges of a matching in the complement of $F$. For every $\varepsilon>0$ and all large $n$

$$R(C_4,F\vee nK_1)\le n+m\sqrt n+2m-2\nu+\varepsilon.$$

If $m\ge2$, then for every $\varepsilon>0$ there are infinitely many $n$ with $R(C_4,F\vee nK_1)\ge n+m\sqrt n+m-\varepsilon$. So if the complement of $F$ has a perfect matching, then $\limsup_{n\to\infty}(R(C_4,F\vee nK_1)-n-m\sqrt n)=m$.

### Proof of Theorem H

The lower bound is $R(C_4,H)\ge R(C_4,K_{m,n})\ge q^2+q+2$ [HM96, (21)]. For the upper bound let $G$ be a graph without $C_4$ on $N=q^2+q+2$ vertices. Put $g(k)=k(q+1)-\binom k2$, so $N-g(m)=n$. Call a set $T$ of vertices *good* if $|N[T]|\le g(|T|)$, and *flat* if every vertex of $T$ has at most one neighbour in $T$.

It is enough to find a good set $T$ with $m$ elements that induces in $G$ a subgraph of a perfect matching (if $m$ is even), or of the union of a triangle and a matching that covers the other $m-3$ vertices (if $m$ is odd). Then the at least $n$ vertices outside $N[T]$ and $T$ give $M$ in the complement. A flat set $T$ with $m$ elements has this property: it induces some disjoint edges and isolated vertices. For even $m$ we pair up the isolated vertices. For odd $m$ we pair up all isolated vertices but one, and the last one and a pair are the vertices of the triangle. (The edges that we add here need not be edges of $G$.) **Suppose that there is no good flat set with $m$ elements.** Let $e(v)=\deg(v)-q-1$.

**Step 1: very low vertices.** Let $V_0=\lbrace v:e(v)\le-m\rbrace$. Then $|V_0|<4m^2$. If not, $V_0$ contains $m$ independent vertices: a $C_4$-free graph on $M'$ vertices has a vertex of degree at most $\sqrt{M'}+1$, so we can choose $m$ vertices one after the other and delete at most $\sqrt{|V_0|}+2$ vertices each time, and $(m-1)(\sqrt{|V_0|}+2)<|V_0|$. These $m$ vertices cover at most $m(q+2-m)\le g(m)$ vertices, so they form a good flat set, a contradiction.

All degrees are at most $2q$. Every vertex $w\ne v$ is adjacent to at most one neighbour of $v$, so $\sum_{u\in N(v)}(\deg(u)-1)\le N-1$. All but $4m^2$ terms are at least $q+1-m$. So $\deg(v)\le4m^2+\frac{q^2+q+1}{q+1-m}\le4m^2+q+m+1\le2q$.

**Step 2: low vertices.** Let $L=\lbrace v:e(v)\le-1\rbrace$ and $\ell=|L|$. Let $p(v)$ be the number of the vertices $x\ne v$ that have no common neighbour with $v$, and $2P=\sum p(v)$. Put $E=-\sum_ve(v)$. Every pair has at most one common neighbour, so $\sum\deg(v)(\deg(v)-1)=N(N-1)-2P$, that is,
$$\sum_ve(v)^2+2P=N+(2q+1)E.\qquad(\mathrm{H1})$$
We have $E\le\sum_{v\in L}|e(v)|\le m\ell+4m^2(q+1)$, and hence $2P\le9m^2q^2+2.1mq\ell$. Let $Z_1=\lbrace v:p(v)\ge10mq\rbrace$. Then $|Z_1|\le\frac{2P}{10mq}\le0.9mq+0.21\ell$.

Choose vertices $x_1,x_2,\dots$ in $L\setminus Z_1$ one after the other such that the new vertex is not in $N[x_i]$, has a common neighbour with $x_i$, and is not adjacent to the common neighbour of $x_i$ and $x_j$, for all earlier $x_i,x_j$. As long as fewer than $m$ vertices are chosen, these conditions exclude at most $m(q+1)+m\cdot10mq+\binom m2\cdot2q\le12m^2q$ vertices. If $m$ vertices can be chosen, they are independent, and the common neighbours of the $\binom m2$ pairs are different. So they cover exactly $\sum(\deg(x_i)+1)-\binom m2\le g(m)$ vertices, a contradiction. Hence $\ell\le|Z_1|+12m^2q$, and $\ell\le16m^2q$. So
$$\sum_{v\in L}|e(v)|\le19m^3q,\qquad E\le19m^3q,\qquad\sum_ve(v)^2+2P\le39m^3q^2.\qquad(\mathrm{H2})$$
By (H1) also $\sum e(v)\le\frac N{2q+1}\le q$.

**Step 3: usable edges.** Let $Z=\lbrace v:p(v)\ge q\rbrace$; then $|Z|\le39m^3q$. Call an edge $xy$ *usable* if it is in a triangle, $x,y\notin Z$ and $e(x)+e(y)\le0$. There are at least $0.08q^3/m$ usable edges. Let $\mathcal E$ be the set of edges. $2|\mathcal E|=N(q+1)-E\ge q^3$. By (H1) and (H2)
$$\sum_{xy\in\mathcal E}(e(x)+e(y))=\sum_v\deg(v)\cdot e(v)=(q+1)\sum_ve(v)+\sum_ve(v)^2\le20m^3q^2$$
(it is at most $N+qE$ if $E\ge0$, and at most $(q+1)q+N$ if $E<0$). At most $4m^2q$ edges have an end in $V_0$, and for them $e(x)+e(y)\ge-2(q+1)$. For the other edges $e(x)+e(y)\ge-2m$. Let $h$ be the number of edges with $e(x)+e(y)\ge1$ and $l$ the number of edges with $e(x)+e(y)\le0$ and no end in $V_0$. Then $h+l+4m^2q\ge\frac12q^3$ and $h-2ml-8m^2q(q+1)\le20m^3q^2$. So $(2m+1)l\ge\frac12q^3-25m^3q^2\ge0.47q^3$ and $l\ge0.18q^3/m$. At most $P\le20m^3q^2$ edges are in no triangle, and at most $2q|Z|\le78m^3q^2$ have an end in $Z$. As $98m^3q^2\le0.098q^3/m$, the claim follows.

**Step 4: extension.** Let $S$ be a good set with $\kappa\le m-2$ elements and $S\cap Z=\varnothing$. Then there is a usable edge $xy$ with $x,y\notin N[S]$ such that $S\cup\lbrace x,y\rbrace$ is good. This is Step 5 in the proof of Theorem E: with $W=N[S]$, $|W|\le m(q+1)$, a usable edge $xy$ in the triangle $xyz$ is blocked if $x$, $y$ or $z$ is in $W$, or $x$ or $y$ has no common neighbour with some $t\in S$, or $x$ or $y$ is adjacent to a common neighbour of two elements of $S$. At most $3m(q+1)\cdot2q+2q\cdot mq+2q\cdot2q\binom m2\le12m^2q^2<0.08q^3/m$ edges are blocked. For an edge that is not blocked $|W\cap(N[x]\cup N[y])|\ge2\kappa$ and $|N[x]\cup N[y]|\le2q+1$, so $|N[S\cup\lbrace x,y\rbrace]|\le g(\kappa)+2q+1-2\kappa=g(\kappa+2)$. Since $x,y\notin N[S]$, the only new edge inside the set is $xy$.

**Step 5: the end.** If $m$ is even, start with $S=\varnothing$. After $\frac m2$ extensions we have a good flat set with $m$ elements, a contradiction. Let $m$ be odd. If there is a vertex $v\notin Z$ with $e(v)\le-1$, start with $S=\lbrace v\rbrace$; again we get a good flat set with $m$ elements. If not, $L\subseteq Z$. Let $H'=\lbrace v:e(v)\ge1\rbrace$. By (H2) $|H'|\le\sum e(v)+\sum_{v\in L}|e(v)|\le20m^3q$. At most $2q(|H'|+|Z|)$ edges have an end in $H'\cup Z$, at most $q(|H'|+|Z|)$ are in a triangle whose third vertex is there, and at most $20m^3q^2$ are in no triangle. These are at most $200m^3q^2<\frac12q^3$ edges. So there is a triangle $xyz$ with vertices of degree $q+1$ outside $Z$. It covers $3+3(q-1)=3q=g(3)$ vertices, so $\lbrace x,y,z\rbrace$ is good. After $\frac{m-3}2$ extensions we have a good set with $m$ elements that induces a triangle and a matching. ∎

### Proof of Theorem I

(S') Let $\eta>0$ and let $N$ be large. Every $C_4$-free graph on $N$ vertices has a flat set $T$ of $m$ vertices with at most $\nu$ edges inside such that $|N[T]|\le m\sqrt N-\frac{m^2}2+2m-2\nu+\eta$.

(S') implies the upper bound. If $G$ has $N=R(C_4,F\vee nK_1)-1$ vertices, no $C_4$ and no $F\vee nK_1$ in its complement, then $|N[T]|\ge N-n+1$ for every such $T$, because the at most $\nu$ edges inside $T$ can be placed on a matching of the complement of $F$. So $N+1\le n+m\sqrt N-\frac{m^2}2+2m-2\nu+\eta$. As in the proof of Theorem G, $\sqrt N\le\sqrt n+\frac m2+o(1)$, and the bound follows. If the complement of $F$ has a perfect matching, then $2\nu=m$, and the lower bound follows from $K_{m,n}\subseteq F\vee nK_1$ and Theorem G.

*Proof of (S').* Suppose that it fails for $G$. We follow the proof of (G0) and only say what changes. **Degrees.** The set $V_0$ of the vertices of degree at most $\sqrt N-m$ contains no $m$ independent vertices, since they would cover at most $m(\sqrt N-m+1)$ vertices. So $|V_0|<4m^2$ as in Step 1 above. All other vertices have degree at least $\sqrt N-m$, and $\sum_{u\in N(v)}(\deg(u)-1)\le N-1$ gives $\deg(v)\le\sqrt N+O(1)$ for all $v$. The bounded number of vertices in $V_0$ changes no asymptotic statement in Steps 2 to 5 of the proof of (G0); there we only choose vertices, edges and triangles outside $V_0$. **Light edges.** By Step 5 there, for every $\eta'>0$ a positive proportion of the edges satisfies $|N[x]\cup N[y]|\le2\sqrt N+\eta'$. **Vertices.** By (G1) the average degree is at most $\sqrt N+\frac12$, and all degrees outside $V_0$ are at least $\sqrt N-m$. So for every $\eta'>0$ a positive proportion of the vertices has degree at most $\sqrt N+\frac12+\eta'$. **Choice of $T$.** Choose $\nu$ such edges and $m-2\nu$ such vertices one after the other in general position. The set $T$ of all these vertices is flat with $\nu$ edges inside. By (G3)
$$|N[T]|\le\nu(2\sqrt N+\eta')+(m-2\nu)(\sqrt N+\tfrac32+\eta')-\tbinom m2+\nu\le m\sqrt N-\tfrac{m^2}2+2m-2\nu+m\eta'.$$
With $\eta'=\eta/m$ this is a contradiction. ∎
