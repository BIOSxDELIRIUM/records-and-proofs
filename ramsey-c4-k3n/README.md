# Ramsey numbers of the four-cycle versus complete bipartite graphs

**BIOSxDELIRIUM lab**

Version 4, 23 December 2026. New in this version: Theorems F and G (Sections 8 and 9). Theorem E and the case $q=3$ of Theorem D were new in version 3, Theorem D for $q\ge4$ in version 2. Version 1 had the title "The Ramsey numbers $R(C_4,K_{3,n})$ and regular graphs of girth five".

## Abstract

For graphs $G$ and $H$, the Ramsey number $R(G,H)$ is the least $N$ such that every graph on $N$ vertices contains $G$ or has $H$ in its complement. We prove that

$$R(C_4,K_{3,(q-1)^2})=q^2+q-1\qquad\text{for every odd prime power }q,$$

$$R(C_4,K_{4,q^2-3q+4})=q^2+q+2\qquad\text{for every prime power }q\ge3.$$

The second result answers a question of Harborth and Mengersen (1996). We also show that their lower bound $R(C_4,K_{m,n})\ge q^2+q+2$ for $n=q^2-(m-1)q+\binom{m-1}2+1$ is exact for every $m\ge2$ and every prime power $q\ge200m^3$. For $m\ge5$ and small $q$ the value is open.

For every fixed $m\ge2$ and $n\to\infty$ we show

$$R(C_4,K_{m,n})\le n+m\sqrt n+m+\delta_m+o(1),\qquad\delta_m=0\text{ for even }m,\quad\delta_m=\tfrac12\text{ for odd }m,$$

and for even $m$ this is best possible. The known bounds have a quadratic function of $m$ in the place of $m+\delta_m$. For $K_{4,n}$ we also improve the bound of 1996 for all $n\ge1025$.

For $q=3$ the first formula is the known value $R(C_4,K_{3,4})=11$. For $q\ge 5$ the values $29, 55, 89, 131, 181,\dots$ are new to our knowledge. The upper bound in this formula is a case of a general result. Let $n=(p-1)^2+s$ with $p\le s\le2p-1$. Harborth and Mengersen (1996) proved $R(C_4,K_{3,n})\le n+3p+2$. We show that this bound is attained if and only if there is a $(p+1)$-regular graph of girth at least 5 on $n+3p+1$ vertices (for $s=2p-1$ we need $p$ even). So it is never attained when $p$ is even and $s$ is odd. The lower bound comes from the Erdős–Rényi polarity graph of $PG(2,q)$ minus three points, a suitable self-polar triangle. For $s=p\ge3$ we prove more: $R(C_4,K_{3,n})\le n+3p$, unless there is a Moore graph of degree $p+1$. By the Hoffman–Singleton theorem this holds for all $p\ge3$ except $p=6$ and possibly $p=56$. All results except the bound for general $m$ and $n\to\infty$ are formalized in Lean 4 with Mathlib, and three kernels accept the proofs. A few small values found by computer are listed separately.

## 1. Introduction

All graphs are finite and simple, and "contains" means "contains as a not necessarily induced subgraph". The numbers $R(C_4,K_{1,n})$ have been studied since Parsons [Par75]. For $K_{m,n}$ with $m\ge2$ the basic source is Harborth and Mengersen [HM96]. Throughout let

$$n=(p-1)^2+s,\qquad 1\le s\le2p-1,$$

so that $p=\lceil\sqrt n\rceil$. Theorem 3(i) of [HM96] states, for $n\ge3$,

$$R(C_4,K_{3,n})\le\begin{cases}n+3p,&1\le s\le p-1,\cr n+3p+2,&p\le s\le 2p-1,\end{cases}\qquad(1)$$

with equality for $s=1$ when $p$ is a prime power. Beyond this family, exact values of $R(C_4,K_{3,n})$ were known for $3\le n\le10$ [Lor06] and $n=12$ (Shao, see [Rad26, §3.3.1(g)]). We ask when the second bound in (1) is attained. A *graph of girth at least 5* is a graph without triangles and 4-cycles.

**Theorem A.** Let $p\ge2$ and $p\le s\le2p-1$; if $s=2p-1$, let $p$ be even. Let $n=(p-1)^2+s$ and $N=n+3p+1$. A graph on $N$ vertices contains no $C_4$ and has no $K_{3,n}$ in its complement if and only if it is $(p+1)$-regular of girth at least 5.

**Corollary 1.** Under the assumptions of Theorem A, $R(C_4,K_{3,n})=n+3p+2$ if and only if there is a $(p+1)$-regular graph of girth at least 5 on $n+3p+1$ vertices. If $p$ is even and $s$ is odd, then $R(C_4,K_{3,n})\le n+3p+1$.

The second statement follows from the first: $n+3p+1=p^2+p+2+s$ is then odd, and so is $p+1$. The case $s=2p-1$ is $n=p^2$. With $q=p+1$ it reads $R(C_4,K_{3,(q-1)^2})\le q^2+q-1$ for odd $q\ge3$. This is sharp for prime powers.

**Theorem B.** For every prime power $q$, $R(C_4,K_{3,(q-1)^2})\ge q^2+q-1$.

**Corollary 2.** $R(C_4,K_{3,(q-1)^2})=q^2+q-1$ for every odd prime power $q$. If $q\ge4$ is a power of 2, then $R(C_4,K_{3,(q-1)^2})$ is $q^2+q-1$ or $q^2+q$.

**Table 1.** The first members of the family.

| $q$ | 3 | 5 | 7 | 9 | 11 | 13 | 17 | 19 | 23 | 25 | 27 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| $n=(q-1)^2$ | 4 | 16 | 36 | 64 | 100 | 144 | 256 | 324 | 484 | 576 | 676 |
| $R(C_4,K_{3,n})$ | 11 | **29** | **55** | **89** | **131** | **181** | **305** | **379** | **551** | **649** | **755** |
| bound (1) | 12 | 30 | 56 | 90 | 132 | 182 | 306 | 380 | 552 | 650 | 756 |

A Moore graph of degree $D$ is a $D$-regular graph of girth at least 5 on $D^2+1$ vertices. Hoffman and Singleton [HS60] proved that $D\in\lbrace 2,3,7,57\rbrace$ for $D\ge2$; such graphs exist for $D=2,3,7$, and the case $D=57$ is open. For $s=p$ the graphs in Theorem A are the Moore graphs of degree $p+1$. In this case we can go one step further.

**Theorem C.** Let $p\ge3$ and $n=p^2-p+1$, that is, $s=p$. A graph on $n+3p=(p+1)^2$ vertices contains no $C_4$ and has no $K_{3,n}$ in its complement if and only if it is a Moore graph of degree $p+1$ with one vertex deleted.

**Corollary 3.** Let $p\ge3$ and $n=p^2-p+1$. If $p\notin\lbrace 6,56\rbrace$, then $R(C_4,K_{3,n})\le n+3p=(p+1)^2$. For $p=6$, $R(C_4,K_{3,31})=51$. For $p=56$, $R(C_4,K_{3,3081})=3251$ if a Moore graph of degree 57 exists, and $R(C_4,K_{3,3081})\le3249$ otherwise.

**Corollary 4.** $R(C_4,K_{3,13})=25$, $R(C_4,K_{3,24})=41$ and $R(C_4,K_{3,32})=51$.

Theorem 3(ii) of [HM96] is about $K_{4,n}$. With $p$ and $s$ as above it states

$$R(C_4,K_{4,n})\le n+4p+3\quad\text{for }n\ge4,\qquad R(C_4,K_{4,n})\ge n+4p+2\quad\text{if }p+1\text{ is a prime power and }s=p+1.$$

The authors add that they can show equality in the second bound for $n=4$, and continue [HM96, p. 127]: "It seems to be difficult to decide whether equality holds for all $n$ such that $q+1$ is a prime power and $s=q+1$." Their $q$ is our $p$. Now write $q$ for $p+1$. Then $s=p+1$ means $n=(q-2)^2+q=q^2-3q+4$, and $n+4p+2=q^2+q+2$. The answer is yes:

**Theorem D.** Let $q\ge3$ be an integer. Every graph on $q^2+q+2$ vertices contains a $C_4$ or has a $K_{4,q^2-3q+4}$ in its complement. If $q\ge3$ is a prime power, then $R(C_4,K_{4,q^2-3q+4})=q^2+q+2$.

The case $q=3$ is $R(C_4,K_{4,4})=14$, the case $n=4$ of [HM96], where no proof is given. For $q=2$ the first statement is false, since $R(C_4,K_{4,2})=9$ [HM96].

**Table 2.** The first numbers in Theorem D.

| $q$ | 3 | 4 | 5 | 7 | 8 | 9 | 11 | 13 | 16 | 17 |
|---|---|---|---|---|---|---|---|---|---|---|
| $n=q^2-3q+4$ | 4 | 8 | 14 | 32 | 44 | 58 | 92 | 134 | 212 | 242 |
| $R(C_4,K_{4,n})$ | 14 | **22** | **32** | **58** | **74** | **92** | **134** | **184** | **274** | **308** |
| upper bound of [HM96] | 15 | 23 | 33 | 59 | 75 | 93 | 135 | 185 | 275 | 309 |

For $K_{m,n}$ with arbitrary $m$ the lower bound in [HM96, Theorem 4] is $R(C_4,K_{m,n})\ge q^2+q+2$, where $q$ is a prime power and $n=q^2-(m-1)q+\binom{m-1}2+1\ge m$. For $m\le3$ equality holds [HM96], for $m=4$ this is Theorem D. For every $m$ equality holds if $q$ is large:

**Theorem E.** Let $m\ge2$ and $q\ge200m^3$ be integers, and let $n=q^2-(m-1)q+\binom{m-1}2+1$. Every graph on $q^2+q+2$ vertices contains a $C_4$ or has a $K_{m,n}$ in its complement. If $q\ge200m^3$ is a prime power, then $R(C_4,K_{m,n})=q^2+q+2$.

So for every fixed $m\ge2$ the number $R(C_4,K_{m,n})$ is known exactly for infinitely many $n$. We made no attempt to optimize $200m^3$.

For $K_{4,n}$ and general $n$ the upper bound of [HM96, Theorem 3(ii)] is $n+4p+3$. It can be replaced by a bound of the same shape as (1):

**Theorem F.** Let $n\ge17$ and let $p$ and $s$ be as above. (a) If $s\le p-1$, then $R(C_4,K_{4,n})\le n+4p$. (b) If $s\ge p$ and $n\ge1025$, then $R(C_4,K_{4,n})\le n+4p+2$.

Part (b) is sharp for $s=p+1$ when $p+1$ is a prime power, by Theorem D. Part (a) is sharp for $n=27$: any four vertices of the Hoffman–Singleton graph have at most 26 common non-neighbours, so $R(C_4,K_{4,27})\ge51=27+4\cdot6$ and therefore $R(C_4,K_{4,27})=51$.

For fixed $m$ and $n\to\infty$ the upper bound of [HM96, Theorem 4] is $n+m\sqrt n+\frac{m^2+3}2+o(1)$. For books [DLLP25, Theorem 1.6] gives $n+m\lfloor\sqrt n\rfloor+\frac{m^2+9m}4$, which also holds for $K_{m,n}$. The right constant is linear in $m$:

**Theorem G.** Let $m\ge2$ and $\varepsilon>0$, and let $\delta_m=0$ for even $m$ and $\delta_m=\frac12$ for odd $m$. If $n$ is large enough (depending on $m$ and $\varepsilon$), then

$$R(C_4,K_{m,n})\le n+m\sqrt n+m+\delta_m+\varepsilon.$$

For every $m$ there are infinitely many $n$ with $R(C_4,K_{m,n})\ge n+m\sqrt n+m-\varepsilon$. So for even $m$

$$\limsup_{n\to\infty}\bigl(R(C_4,K_{m,n})-n-m\sqrt n\bigr)=m.$$

For $m=2$ and $m=3$ the upper bound follows from Theorems 1 and 3(i) of [HM96]. For $m\ge4$ it is new to our knowledge.

*Remarks.* (i) The known values $R(C_4,K_{3,3})=11$ and $R(C_4,K_{3,9})=20$ attain (1), through the Petersen graph and Robertson's graph [Rob64], the smallest 4-regular graph of girth 5; here $p=2$ and $p=3$. The second example has $s=2p-1$ and $p$ odd. So parity matters in this case. (ii) The least order of a $(p+1)$-regular graph of girth 5 is a much studied problem, see the survey [ExJa]. For $p=4$ it is 30, so $R(C_4,K_{3,n})\le n+13$ for $n=14,15$. For $p=5$ it is 40, so $R(C_4,K_{3,n})\le n+16$ for $n=22,23$. (iii) For an odd prime power $q$, [HM96] gives $R(C_4,K_{3,(q-1)^2+1})=q^2+q+2$. So the Ramsey number grows by 3 when $n$ grows by 1, from $(q-1)^2$ to $(q-1)^2+1$. (iv) For $K_{2,n}$ Dybizbański [Dyb13] improved the bound of [HM96] by 1 under a parity condition, see [Dyb12], and the link with the Moore graph of degree 57, $R(C_4,K_{2,3137})=3251$ if and only if it exists, is in [HM96]. For stars see [Chi26].

*Books.* The book $B_n^{(k)}$ consists of $n$ copies of $K_{k+1}$ that share a $K_k$. It contains $K_{k,n}$, so $R(C_4,K_{k,n})\le R(C_4,B_n^{(k)})$. For $n=q^2-kq+t+\binom k2-k$ it is known that $R(C_4,B_n^{(k)})\le q^2+t$, with equality for many prime powers $q$: Li, Lin and Peng [LLP23] proved this for $k=2$, $q\ge4$ and $0\le t\le q-1$, and Dou, Li, Lin and Peng [DLLP25] for $k\ge3$, $0\le t\le(1-\varepsilon)q$ and $q\ge(320k^4)^{k+1}/\varepsilon^{2k}$. The results here are outside these ranges. Theorems D and E are the case $t=q+2$ of this formula for $K_{k,n}$ in place of the book, for $k=4$ and for all $k\ge2$. In Corollary 2 we have $k=3$ and the Ramsey number $q^2+t$ with $t=q-1$, but our $n$ is larger by 2 than the $n$ of the formula.

*What is checked by machine.* Theorems A to F and Corollaries 1 to 4 are proved in Lean (Section 10). Theorem G is proved in Section 9 on paper; it is not formalized yet. The Lean proofs do not rely on the literature: the second bound in (1) and the Hoffman–Singleton theorem are proved there too.

*Novelty.* We found no source for Theorems A, C, D (with $q\ge4$), E, F and G (with $m\ge4$), for Corollary 2 with $q\ge5$ odd, or for Corollary 4 in: the 2026 edition of the dynamic survey [Rad26]; the scan of [HM96]; arXiv; the 824 Zenodo records from September to 23 December 2026 that mention "Ramsey" (for Theorems D to G all 1,319 such records of 2026); GitHub; the Leaps in Bounds tables. We have not read the full text of [Lor06]; according to [Rad26] and [Dyb12] it determines the values for $3\le n\le10$. For $K_{4,n}$ the survey [Rad26, §3.3] lists exact values only for $n=4,5,6$ (14, 15 and 16) and otherwise refers to [HM96].

## 2. Good graphs and the neighbourhood of a vertex

For a set $T$ of three vertices of a graph $G$ let $U(T)=\bigl(\bigcup_{t\in T}N(t)\bigr)\setminus T$. The complement of $G$ contains $K_{3,n}$ exactly when some $T$ has at least $n$ vertices outside $T$ adjacent to no vertex of $T$. So call a graph on $N$ vertices $(N,n)$-good if it has no $C_4$ and

$$|U(T)|\ge N-n-2\quad\text{for every set }T\text{ of three vertices.}\qquad(2)$$

Then $R(C_4,K_{3,n})>N$ if and only if an $(N,n)$-good graph exists. A graph has no $C_4$ if and only if any two vertices have at most one common neighbour. Write $N[x]=N(x)\cup\lbrace x\rbrace$.

**Lemma 1.** Let $G$ be a $C_4$-free graph on $N$ vertices and $v$ a vertex with neighbours $u_1,\dots,u_d$. Let $R_i=N(u_i)\setminus N[v]$, $r_i=|R_i|$, and let $m_i=1$ if $u_i$ has a neighbour in $N(v)$, $m_i=0$ otherwise.

* (a) Each $u_i$ has at most one neighbour in $N(v)$, and $\deg(u_i)=1+m_i+r_i$.
* (b) The sets $R_i$ are pairwise disjoint, so $\sum r_i\le N-1-d$.
* (c) $|U(\lbrace v,u_i,u_j\rbrace)|=d-2+r_i+r_j$ for $i\ne j$.
* (d) $|U(\lbrace u_i,u_j,u_k\rbrace)|=1+\pi+r_i+r_j+r_k$ for distinct $i,j,k$, where $\pi\in\lbrace 0,1,2,3\rbrace$ is the number of those of $u_i,u_j,u_k$ that have a neighbour in $N(v)\setminus\lbrace u_i,u_j,u_k\rbrace$.

*Proof.* If $u_i$ had two neighbours $u_j,u_k$ in $N(v)$, then $v u_j u_i u_k$ would be a 4-cycle. This gives (a). A vertex $w\in R_i\cap R_j$ gives the 4-cycle $v u_i w u_j$; this gives (b). For (c) and (d) write $N(u_i)$ as the union of $\lbrace v\rbrace$, the possible neighbour of $u_i$ in $N(v)$, and $R_i$. In (c) the vertex $v$ covers $N(v)\setminus\lbrace u_i,u_j\rbrace$. In (d) different vertices $u_i$ have different neighbours in $N(v)$: a common one would have two neighbours in $N(v)$, contrary to (a). So all pieces are disjoint. ∎

By (a) the graph induced on $N(v)$ consists of disjoint edges and isolated vertices. We call $u_i$ *matched* if $m_i=1$. If three vertices of $N(v)$ consist of a matched pair and an unmatched vertex, or of three unmatched vertices, then $\pi=0$.

**Lemma 2.** In a $(p+1)$-regular graph of girth at least 5, any three vertices $x,y,z$ satisfy $|N[x]\cup N[y]\cup N[z]|\ge3p+2$.

*Proof.* Each of the three sets has $p+2$ elements. For adjacent $x,y$ we have $N[x]\cap N[y]=\lbrace x,y\rbrace$, since there is no triangle, and for other $x\ne y$ we have $|N[x]\cap N[y]|\le1$. If there are 0 or 1 edges among $x,y,z$, the union has at least $3(p+2)-4$ elements. If $x,y$ and $y,z$ are adjacent, then $y$ is the only common neighbour of $x$ and $z$. So the pairwise intersections have 2, 2 and 1 elements, $y$ lies in all three sets, and the union has $3(p+2)-5+1$ elements. ∎

## 3. When the bound is attained: proof of Theorem A

Let $p,s,n$ be as in Theorem A and $N=n+3p+1=p^2+p+2+s$. Then $N-n-2=3p-1$.

**"If".** Let $G$ be $(p+1)$-regular of girth at least 5. By Lemma 2 any three vertices have at most $N-(3p+2)=n-1$ common non-neighbours outside themselves. So the complement has no $K_{3,n}$.

**"Only if".** Let $G$ be $(N,n)$-good. For a vertex $v$ of degree $d$, Lemma 1 and (2) give

$$r_i+r_j\ge3p+1-d,\qquad r_i+r_j+r_k\ge3p-2-\pi\ge3p-5,\qquad\sum r_i\le p^2+p+1+s-d\le p^2+3p-d.\qquad(3)$$

**Step 1: $d\le p+1$.**

* $d\ge p+5$. The three smallest $r_i$ have sum at least $3p-5$, so the largest of these three is at least $p-1$, and so are the other $d-3$ values. Hence $\sum r_i\ge3p-5+(d-3)(p-1)=d(p-1)-2$, and (3) gives $dp\le p^2+3p+2$. But $dp\ge p^2+5p$.
* $d=p+4$. Here $r_i+r_j\ge2p-3$, so at most one $r_i$ is less than $p-1$, and $\sum r_i\ge(p+3)(p-1)=p^2+2p-3$. But (3) allows at most $p^2+2p-4$.
* $d=p+3$. Here $r_i+r_j\ge2p-2$ and $\sum r_i\le p^2-2+s\le p^2+2p-3$. If some $r_x\le p-2$, the other $p+2$ values are at least $p$ and their sum is at least $p^2+2p$, a contradiction. So all $r_i\ge p-1$ and $\sum r_i\ge(p+3)(p-1)=p^2+2p-3$. This forces $s=2p-1$ and $r_i=p-1$ for all $i$. By assumption $p$ is even, so $d$ is odd and $N(v)$ has an unmatched vertex. Take it together with a matched pair, or, if there is no matched pair, take any three vertices of $N(v)$. Then $\pi=0$ and $|U(T)|=1+3(p-1)=3p-2$, a contradiction.
* $d=p+2$. Here $r_i+r_j\ge2p-1$ and $\sum r_i\le p^2-1+s\le p^2+2p-2$. If all $r_i\ge p$, the sum is at least $p^2+2p$. If some $r_x\le p-1$, it is at least $r_x+(p+1)(2p-1-r_x)\ge(p-1)+(p+1)p=p^2+2p-1$. Both are impossible.

**Step 2: $d=p+1$, and $v$ is in no triangle.** By Step 1 and Lemma 1(a), $r_i\le p-m_i$ for every $v$ and $i$. If $2\le d\le p$, then $r_i+r_j\ge2p+1$, a contradiction. Let $d=0$. By (2) the graph has an edge $xy$, and $|U(\lbrace v,x,y\rbrace)|\le(\deg(x)-1)+(\deg(y)-1)\le2p<3p-1$. Let $d=1$ and $N(v)=\lbrace u\rbrace$. If $u$ has a neighbour $w\ne v$, then $|U(\lbrace v,u,w\rbrace)|\le(\deg(u)-2)+(\deg(w)-1)\le2p-1$. If not, then $|U(\lbrace v,u,w\rbrace)|\le\deg(w)\le p+1<3p-1$ for every other vertex $w$. All this contradicts (2). So $d=p+1$. Now $r_i+r_j\ge2p$ gives $r_i=p$ and $m_i=0$ for all $i$. ∎

*Proof of Corollary 1.* By Theorem A, $R(C_4,K_{3,n})>n+3p+1$ if and only if the regular graph exists, and by (1) always $R(C_4,K_{3,n})\le n+3p+2$. ∎

*Proof of Corollary 4.* The value for $n=13$ is proved at the end of Section 5. Let $\Gamma$ be the Hoffman–Singleton graph, which is 7-regular of girth 5 on 50 vertices. It contains a Petersen graph such that every other vertex has exactly one neighbour in it. Without these 10 vertices it is a 6-regular graph of girth at least 5 on 40 vertices. So Corollary 1 with $p=5$, $s=8$ gives $R(C_4,K_{3,24})=24+15+2$. By Lemma 2 three vertices of $\Gamma$ have at most $50-20=30$ common non-neighbours, so $R(C_4,K_{3,32})\ge R(C_4,K_{3,31})\ge51$. Corollary 1 with $p=6$, $s=7$ gives $R(C_4,K_{3,32})\le32+18+1$. ∎

## 4. The lower bound: proof of Theorem B

Let $K$ be the field with $q$ elements.

**Lemma 3.** If $q$ is odd, there is $t\in K$ such that $1+t^2$ is not a square in $K$.

*Proof.* Let $x$ be a non-square. The sets $\lbrace a^2:a\in K\rbrace$ and $\lbrace x-b^2:b\in K\rbrace$ have $(q+1)/2$ elements each, so they meet, and $x=a^2+b^2$. Here $a\ne0$, since $x$ is not a square. Then $1+(b/a)^2=x/a^2$ is not a square. ∎

The points of $PG(2,q)$ are the one-dimensional subspaces of $K^3$. Write $x\perp y$ if $x\cdot y=0$ for the standard dot product. We use three facts. There are $q^2+q+1$ points. Every point is orthogonal to exactly $q+1$ points (it may be one of them). Two different points have at most one common orthogonal point.

If $q$ is odd, fix $t$ as in Lemma 3. If $q$ is even, let $t=0$. Put $\beta=1+t^2$; then $\beta\ne0$. Let

$$s_1=(0,0,1),\qquad s_2=(1,t,0),\qquad s_3=(-t,1,0).$$

These vectors are pairwise orthogonal, with $s_1\cdot s_1=1$ and $s_2\cdot s_2=s_3\cdot s_3=\beta$. So they are three different points and a basis of $K^3$.

**Lemma 4.** Let $a,b,c$ be points different from $s_1,s_2,s_3$, and suppose that each of the six points $a,b,c,s_1,s_2,s_3$ is orthogonal to at least one of $a,b,c$. Then $q$ is even and $a,b,c$ have a common orthogonal point.

*Proof.* A point $x\notin\lbrace s_1,s_2,s_3\rbrace$ is orthogonal to at most one $s_i$: if $x\perp s_i$ and $x\perp s_j$, then $x$ and the third vertex $s_k$ are both orthogonal to $s_i$ and to $s_j$, so $x=s_k$. Hence, after renaming $a,b,c$, we have $a\perp s_1$, $b\perp s_2$, $c\perp s_3$, and no other orthogonality between $\lbrace a,b,c\rbrace$ and $\lbrace s_1,s_2,s_3\rbrace$. In coordinates,

$$a=a_2s_2+a_3s_3,\qquad b=b_1s_1+b_3s_3,\qquad c=c_1s_1+c_2s_2,$$

with all six coefficients different from 0. Then $a\cdot b=\beta a_3b_3$, $a\cdot c=\beta a_2c_2$ and $b\cdot c=b_1c_1$ are not 0. Since each of $a,b,c$ is orthogonal to one of $a,b,c$, we get $a\cdot a=b\cdot b=c\cdot c=0$, that is,

$$a_2^2+a_3^2=0,\qquad b_1^2+\beta b_3^2=0,\qquad c_1^2+\beta c_2^2=0.$$

Let $q$ be odd. The first and the third equation give $(a_3c_1)^2=\beta(a_2c_2)^2$, so $\beta$ is a square. This contradicts the choice of $t$. Let $q$ be even. Then $\beta=1$ and $0=a_2^2+a_3^2=(a_2+a_3)^2$, so $a_2=a_3$. In the same way $b_1=b_3$ and $c_1=c_2$. So $a,b,c$ are the points $s_2+s_3$, $s_1+s_3$, $s_1+s_2$, and all three are orthogonal to $(1,1,1)$. ∎

*Proof of Theorem B.* Let $G$ be the graph whose vertices are the $q^2+q-2$ points other than $s_1,s_2,s_3$, where different orthogonal points are adjacent. Two different points have at most one common orthogonal point, so $G$ has no $C_4$. Let $a,b,c$ be three vertices of $G$, and let $W$ be the set of points of the plane orthogonal to at least one of them. Each of $a,b,c$ is orthogonal to $q+1$ points, where a point orthogonal to itself is counted, and any two of them to at most one common point. By inclusion–exclusion $|W|\ge3(q+1)-3=3q$, and $|W|\ge3q+1$ if $a,b,c$ have a common orthogonal point. A vertex of $G$ outside $\lbrace a,b,c\rbrace$ that is adjacent to none of $a,b,c$ is a point outside $W'=W\cup\lbrace a,b,c,s_1,s_2,s_3\rbrace$. By Lemma 4, either one of the six points is not in $W$, or $a,b,c$ have a common orthogonal point. In both cases $|W'|\ge3q+1$. So $a,b,c$ have at most $q^2+q+1-(3q+1)=(q-1)^2-1$ common non-neighbours, and the complement of $G$ has no $K_{3,(q-1)^2}$. ∎

*Proof of Corollary 2.* Combine Theorem B with Corollary 1 and with (1), for $p=q-1$ and $s=2p-1$. ∎

*Remarks.* (i) For odd $q$ the choice of $t$ matters. If $q\equiv1\pmod4$ and $1+t^2$ is a non-zero square, then each side of the triangle carries points with $x\cdot x=0$, and three of them, one on each side and not collinear, have exactly $(q-1)^2$ common non-neighbours. (ii) Let $q\ge4$ be a power of 2. By Lemma 2, $R(C_4,K_{3,(q-1)^2})=q^2+q$ if there is a $q$-regular graph of girth at least 5 on $q^2+q-1$ vertices. For $q=4$ this is Robertson's graph. For $q=8$ it would have 71 vertices; the smallest known 8-regular graph of girth 5 has 80 [ExJa].

## 5. Moore graphs: proof of Theorem C

Let $p\ge3$, $n=p^2-p+1$ and $N=n+3p=(p+1)^2$. Now $N-n-2=3p-2$.

**"If".** By Lemma 2 three vertices of a Moore graph $\Gamma$ of degree $p+1$ have at most $(p+1)^2+1-(3p+2)=n-1$ common non-neighbours. So neither $\Gamma$ nor $\Gamma$ minus a vertex has a $K_{3,n}$ in its complement.

**"Only if".** Let $G$ be $(N,n)$-good. For adjacent vertices $v,u$ let $r_v(u)=|N(u)\setminus N[v]|$. These are the numbers $r_i$ of Lemma 1. For a vertex $v$ of degree $d$, Lemma 1 and (2) give

$$r_i+r_j\ge3p-d,\qquad r_i+r_j+r_k\ge3p-3-\pi\ge3p-6,\qquad\sum r_i\le p^2+2p-d.\qquad(4)$$

If $\sum r_i=p^2+2p-d$, then every vertex outside $N[v]$ is in some $R_i$, that is, has a common neighbour with $v$.

**Step 1: degrees.**

* $d\ge p+5$. The three smallest $r_i$ have sum at least $3p-6$, so all others are at least $p-2$ and $\sum r_i\ge d(p-2)$. By (4) $d(p-1)\le p^2+2p$, but $(p+5)(p-1)>p^2+2p$.
* $d=p+4$. Here $r_i+r_j\ge2p-4$ and $\sum r_i\le p^2+p-4$. If some $r_x\le p-3$, all others are at least $p-1$ and the sum is at least $(p+3)(p-1)$, impossible. So all $r_i\ge p-2$, and $\sum(r_i-p+2)\le p^2+p-4-(p+4)(p-2)=4-p\le1$. So at least $d-1\ge6$ of the $r_i$ are equal to $p-2$. For any three of them (4) gives $\pi\ge3p-3-3(p-2)=3$. So each of these vertices has a neighbour in $N(v)$, and no two of them are adjacent. Hence they are all adjacent to the one remaining vertex of $N(v)$, contrary to Lemma 1(a).
* $d=p+3$. Here $r_i+r_j\ge2p-3$ and $\sum r_i\le p^2+p-3$. At most one $r_i$ is less than $p-1$, so $\sum r_i\ge(p+2)(p-1)=p^2+p-2$. Impossible.
* $d=p+2$. Here $r_i+r_j\ge2p-2$ and $\sum r_i\le p^2+p-2=(p+2)(p-1)$. If some $r_x\le p-2$, all others are at least $p$ and the sum is at least $p(p+1)$, impossible. So all $r_i=p-1$, and the sum is equal to its bound.
* $d=p+1$. Here $r_i+r_j\ge2p-1$ and $\sum r_i\le p^2+p-1$. If some $r_x\le p-2$, all others are at least $p+1$ and the sum is at least $p(p+1)$, impossible. So all $r_i\ge p-1$, and at most one of them equals $p-1$. If none does, the sum is at least $p(p+1)$. So exactly one $r_i$ equals $p-1$, all others equal $p$, and the sum is equal to its bound.
* $d=p$. All degrees are at most $p+2$, so all $r_i\le p+1$ by Lemma 1(a), and $r_i+r_j\ge2p$ gives $r_i\ge p-1$.
* $2\le d\le p-1$. Here $r_i+r_j\ge2p+1$, so some neighbour $u$ of $v$ has $r\ge p+1$ and degree $p+2$. By the case $d=p+2$ every neighbour of $u$ has degree at least $1+(p-1)=p$. But $v$ is a neighbour of $u$.
* $d\le1$. If $x,y$ are adjacent, then $N(x)\cup N(y)$ has $\deg(x)-1+r_x(y)$ elements other than $x,y$. By the cases above this is at most $2p$ if $\deg(x)\ge p$, and it is at most $p+1$ if $\deg(x)=1$. If $d=0$, take $T=\lbrace v,x,y\rbrace$ for an edge $xy$; then $|U(T)|\le2p<3p-2$. Let $N(v)=\lbrace u\rbrace$. If $u$ has a neighbour $w\ne v$, take $T=\lbrace v,u,w\rbrace$; then $|U(T)|\le2p$ again. If not, then $|U(\lbrace v,u,w\rbrace)|\le\deg(w)\le p+2<3p-2$ for any other $w$.

So the vertices fall into classes $A$, $B$, $C$ of degrees $p$, $p+1$, $p+2$, and

* (D0) $r_v(u)\ge p-1$ for all adjacent $v,u$;
* (D1) if $v\in B\cup C$, every vertex outside $N[v]$ has a common neighbour with $v$;
* (D2) if $v\in C$, all $r_v(u)=p-1$; if $v\in B$, one neighbour $u$ has $r_v(u)=p-1$ and all others have $r_v(u)=p$.

Recall that $\deg(u)=1+m+r_v(u)$, where $m=1$ if the edge $vu$ lies in a triangle and $m=0$ if not.

**Step 2: neighbourhoods.**

* (a) No triangle contains a vertex of $A$. A vertex $u$ of a triangle has $\deg(u)=2+r_v(u)\ge p+1$ by (D0), where $v$ is another vertex of the triangle.
* (b) $C$ contains no edge, and every edge from $c\in C$ to $u\in B$ lies in a triangle $cuu'$ with $u'\in B$. By (D2) a neighbour $u$ of $c$ has degree $p$ or $p+1$, and $p+1$ only if $m=1$. The third vertex $u'$ is not in $A$ by (a), and not in $C$.
* (c) Every triangle contains a vertex of $C$. Otherwise by (a) it is $xyz$ with $x,y,z\in B$. Then $\deg(y)=\deg(z)=p+1$ gives $r_x(y)=r_x(z)=p-1$. By (D2) only one neighbour of $x$ has this value, a contradiction.
* (d) Every $b\in B$ has exactly one neighbour outside $B$. Let $u_0$ be the neighbour with $r_b(u_0)=p-1$. A neighbour $u\ne u_0$ has degree $p+1$ or $p+2$, and $p+2$ exactly when $bu$ is in a triangle $buw$. In that case $w=u_0$, because otherwise $w$ also has degree $p+2$, contrary to (b). So if $u_0$ is in no triangle with $b$, then $u_0\in A$ and all other neighbours are in $B$. If $bu_0w$ is a triangle, then $u_0\in B$, $w\in C$, and all other neighbours are in $B$, since $u_0$ has at most one neighbour in $N(b)$.

**Step 3: $A$ contains no edge.** Let $a,a'\in A$ be adjacent. First, $a$ has no common neighbour with a vertex $x\in A\setminus\lbrace a,a'\rbrace$: if $c$ is one, then $U(\lbrace a,a',x\rbrace)$ is contained in the union of $N(a)\setminus\lbrace a'\rbrace$, $N(a')\setminus\lbrace a\rbrace$ and $N(x)\setminus\lbrace c\rbrace$ and has at most $3(p-1)<3p-2$ elements. Second, $r_a(a')=p-1$, so by (4) every other neighbour $u$ of $a$ has $r_a(u)\ge p+1$ and is in $C$. So $a$ has a neighbour $c\in C$, and in the same way $a'$ has a neighbour $c'\in C$. By (a) $c\ne c'$, by (b) $c$ and $c'$ are not adjacent, so by (D1) they have a common neighbour $u$. By (b) $u\notin C$, and by (d) $u\notin B$. So $u\in A$. If $u=a$ or $u=a'$, there is a triangle $aa'c'$ or $aa'c$, contrary to (a). Otherwise $c$ is a common neighbour of $a$ and $u$, which we have excluded.

**Step 4: every $c\in C$ is adjacent to every $a\in A$.** If not, they have a common neighbour $u$ by (D1). But $u\notin C$ by (b), $u\notin B$ by (d), and $u\notin A$ by Step 3.

**Step 5: if $x,z\in B$ are adjacent, $x$ has a neighbour $c\in C$ and $z$ has a neighbour $c'\in C$, then $c=c'$.** Suppose $c\ne c'$. By (b) there is a triangle $zz'c'$ with $z'\in B$. By (d) $c$ is adjacent neither to $z$ nor to $z'$; in particular $x\ne z'$. The vertices $x$ and $z'$ are not adjacent, since otherwise $x$ and $c'$ have the common neighbours $z,z'$. By (D1) $c$ and $z'$ have a common neighbour $w$. The vertices $c',z,w$ are different neighbours of $z'$, because $w$ is adjacent to $c$, while $c'$ and $z$ are not.

Let $y$ be one of the $p-1$ neighbours of $x$ other than $c$ and $z$. By (d) $y\in B$. It is not $z'$, and it is not adjacent to $z'$, since otherwise $xyz'z$ is a 4-cycle. So by (D1) $y$ and $z'$ have a common neighbour $f(y)$. Here $f(y)\ne c'$, since otherwise $x$ and $c'$ have the common neighbours $y,z$. Also $f(y)\ne z$, since otherwise $xyz$ is a triangle in $B$, contrary to (c). And $f(y)\ne w$, since otherwise $x$ and $w$ have the common neighbours $y,c$. If $f(y)=f(y')$ with $y\ne y'$, then $x$ and $f(y)$ have the common neighbours $y,y'$. So $f$ is an injective map from a set of $p-1$ elements to $N(z')\setminus\lbrace c',z,w\rbrace$, which has $p-2$ elements. Contradiction.

**Step 6: there is no edge between $B$ and $C$.** Let $x\in B$ and $c\in C$ be adjacent, and let $xx'c$ be the triangle from (b). Since $\deg(x)\ge3$, $x$ has a further neighbour $y$, and $y\in B$ by (d). Let $z$ be the neighbour of $y$ outside $B$. Then $z\ne c$, since otherwise $x$ and $c$ have the common neighbours $x',y$. If $z\in A$, then $z$ is adjacent to $c$ by Step 4 and $xyzc$ is a 4-cycle. If $z\in C$, then $z=c$ by Step 5. Both are impossible.

**Step 7: $C$ is empty.** Let $c\in C$. By (b) and Step 6 its $p+2$ neighbours are in $A$. Let $a$ be one of them and $b\ne c$ another neighbour of $a$. By Step 3 $b\notin A$. If $b\in C$, then by Step 4 $b$ and $c$ have all vertices of $A$ as common neighbours. So $b\in B$. Let $a_1\ne a$ be one of the other $p+1$ neighbours of $c$. By (d) it is not adjacent to $b$, so by (D1) they have a common neighbour $g(a_1)$. It is not $a$ by Step 3, so it is in $B$ by (d). By (d) again $g$ is injective. So $p+1\le|N(b)\setminus\lbrace a\rbrace|=p$. Contradiction.

**Step 8: the end.** All vertices are in $A\cup B$. There is no edge in $A$, and every vertex of $B$ has exactly one neighbour in $A$. Counting the edges between $A$ and $B$ we get $|B|=p|A|$, so $(p+1)|A|=(p+1)^2$ and $|A|=p+1$. Add a new vertex adjacent to all of $A$. The new graph is $(p+1)$-regular on $(p+1)^2+1$ vertices. By (c) $G$ has no triangle. A triangle through the new vertex would need an edge in $A$, and a 4-cycle through it would need a vertex of $B$ with two neighbours in $A$. So the new graph is a Moore graph, and $G$ is this graph minus a vertex. ∎

*Proof of Corollary 3.* If $p\notin\lbrace 6,56\rbrace$, there is no Moore graph of degree $p+1$ [HS60], so by Theorem C there is no $((p+1)^2,n)$-good graph, and $R(C_4,K_{3,n})\le(p+1)^2$. If a Moore graph of degree $p+1$ exists, Corollary 1 gives $R(C_4,K_{3,n})=n+3p+2=(p+1)^2+2$. For $p=6$ this is the Hoffman–Singleton graph. ∎

*End of the proof of Corollary 4.* By Corollary 3 with $p=4$, $R(C_4,K_{3,13})\le25$. The graph on 24 vertices in the file `points/K3_13-gt-24.json` has no $C_4$, and any three of its vertices have at most 12 common non-neighbours. So $R(C_4,K_{3,13})>24$. ∎

## 6. $K_{4,n}$: proof of Theorem D

Let $q\ge3$, $n=q^2-3q+4$ and $N=q^2+q+2$.

**Lower bound** [HM96]. Let $q$ be a prime power, and let the vertices be all $q^2+q+1$ points of $PG(2,q)$, where different orthogonal points are adjacent. This graph has no $C_4$. Four points are orthogonal to at least $4(q+1)-6=4q-2$ points altogether, since any two of them have at most one common orthogonal point. So four vertices have at most $q^2+q+1-(4q-2)=n-1$ common non-neighbours, and $R(C_4,K_{4,n})\ge q^2+q+2$.

**Upper bound.** Suppose that $G$ is a graph on $N$ vertices without $C_4$ and without $K_{4,n}$ in its complement. For a set $T$ of vertices let $N[T]$ be the union of the sets $N[t]$ with $t\in T$. The vertices outside $N[T]$ are not in $T$ and not adjacent to a vertex of $T$, so there are at most $n-1$ of them if $T$ has four elements:

$$|N[T]|\ge N-n+1=4q-1\quad\text{for every set }T\text{ of four vertices.}\qquad(5)$$

For adjacent vertices $v,u$ let $r_v(u)=|N(u)\setminus N[v]|$, as in Section 5. By Lemma 1(a) $\deg(u)=1+m+r_v(u)$, where $m=1$ if the edge $vu$ is in a triangle and $m=0$ if not. Let $F(v)$ be the set of the vertices outside $N[v]$ that have no common neighbour with $v$. By Lemma 1(b) every vertex $v$ of degree $d$ satisfies

$$|F(v)|+\sum_{u\in N(v)}r_v(u)=q^2+q+1-d.\qquad(6)$$

Let $u_1,u_2,\dots$ be different neighbours of $v$. The set $N[\lbrace v,u_1,u_2,u_3\rbrace]$ consists of $N[v]$ and three disjoint sets with $r_v(u_i)$ elements. The set $N[\lbrace u_1,u_2,u_3,u_4\rbrace]$ consists of $v$, the four $u_i$, at most four more neighbours of $v$, and four sets with $r_v(u_i)$ elements. So (5) gives

$$r_v(u_1)+r_v(u_2)+r_v(u_3)\ge4q-2-d,\qquad r_v(u_1)+r_v(u_2)+r_v(u_3)+r_v(u_4)\ge4q-10.\qquad(7)$$

Steps 1 to 8 are for $q\ge4$; the case $q=3$ follows at the end of this section.

**Step 1: $d\le q+1$.** If any $k$ of $d$ numbers have sum at least $S$, then all $d$ numbers have sum at least $dS/k$. Let $d\ge q+2$. If $d\le3q-1$, the first part of (7) and (6) give $d(4q-2-d)\le3(q^2+q+1-d)$, that is, $d(4q+1-d)\le3(q^2+q+1)$. But $(d-q-2)(3q-1-d)\ge0$, so $d(4q+1-d)\ge(q+2)(3q-1)=3q^2+5q-2$, which is larger. If $d\ge3q$, the second part of (7) and (6) give $d(4q-10)\le4(q^2+q+1-d)$, that is, $d(4q-6)\le4(q^2+q+1)$. But $3q(4q-6)$ is larger.

**Step 2: if $d=q+1$, then $r_v(u)=q-1$ for all $u\in N(v)$, except possibly for one $u$ with $r_v(u)=q$.** By (6) the sum of all $r_v(u)$ is at most $q^2=(q+1)(q-1)+1$. So it is enough to show that $r_v(u)\ge q-1$ for all $u$. Suppose $r_v(a)\le q-2$, and let $b$ be a neighbour other than $a$ with the smallest value. By (7) any three values have sum at least $3q-3$. So $r_v(b)+r_v(c)\ge2q-1$ for each of the other $q-1$ neighbours $c$, and hence $r_v(c)\ge q$. The sum of all values is at least $(3q-3)+(q-2)q=q^2+q-3>q^2$, a contradiction.

It follows that the neighbours of a vertex of degree $q+1$ have degree at least $q$, and that $|F(v)|\le1$ if $\deg(v)=q+1$.

**Step 3: $d\ge q$.** Let $d\le q-1$. By Step 2 the vertex $v$ has no neighbour of degree $q+1$, so $r_v(u)\le q-1$ for all $u\in N(v)$. If $d\ge3$, then (7) gives $3(q-1)\ge4q-2-d$, so $d\ge q+1$, a contradiction. Let $d\le2$. A vertex $x$ and two of its neighbours $y,z$ satisfy

$$|N[\lbrace x,y,z\rbrace]|=1+\deg(x)+r_x(y)+r_x(z)\le3q+1,\qquad(8)$$

by Step 2 if $\deg(x)=q+1$, and because $r_x(y),r_x(z)\le q$ if $\deg(x)\le q$.

* $d=0$. If some $x$ has two neighbours $y,z$, then $|N[\lbrace v,x,y,z\rbrace]|\le3q+2<4q-1$. If not, all degrees are at most 1, and $|N[T]|\le8$ for every set $T$ of four vertices. Both contradict (5).
* $d\in\lbrace 1,2\rbrace$. Let $u\in N(v)$. If $u$ has two neighbours $y,z$ other than $v$, then $|N[\lbrace v,u,y,z\rbrace]|\le3q+2$, since at most one element of $N[v]$ is not in $N[u]$. If not, there is a set $T=\lbrace v,u,a,b\rbrace$ of four vertices that contains $N[v]\cup N[u]$, and $|N[T]|\le2+2(q+2)<4q-1$. Both contradict (5).

So every vertex has degree $q$ or $q+1$. Let $A$ be the set of the vertices of degree $q$ and $B$ the set of the vertices of degree $q+1$.

**Step 4.** Let $w\in A$. Then (a) $w$ is in no triangle, (b) $w$ has at most two neighbours in $A$, and (c) $|F(w)|=1+|N(w)\cap A|\le3$.

(a) Let $wab$ be a triangle. If $a\in B$, then $r_a(w)\ge q-1$ by Step 2, and $\deg(w)=2+r_a(w)\ge q+1$, a contradiction. So $a,b\in A$ and $r_w(a)=r_w(b)=q-2$. For a third neighbour $c$ of $w$ we have $r_w(c)\le q$, and $2(q-2)+q<3q-2$ contradicts (7). (b), (c) By (a) $r_w(u)=\deg(u)-1$ for $u\in N(w)$. This is $q-1$ for $u\in A$ and $q$ for $u\in B$. Three neighbours in $A$ would contradict (7), and (c) follows from (6).

**Step 5.** Let $v\in B$ and $w\in A$ be not adjacent, and let $u_0$ be a common neighbour of them. Call a neighbour $u\ne u_0$ of $v$ typical if it is not adjacent to $u_0$ and $r_v(u)=q-1$. Then all typical vertices except at most one are in $F(w)$.

A typical vertex $u$ is not $w$, and it is not adjacent to $w$, since otherwise $u$ and $u_0$ are two common neighbours of $v$ and $w$. So if $u\notin F(w)$, then $u$ and $w$ have a common neighbour. Suppose that two typical vertices $u,u'$ have common neighbours $c$ and $c'$ with $w$. Then $u_0,c,c'$ are three different vertices: $c$ and $c'$ are not $u_0$, because $u$ and $u'$ are not adjacent to $u_0$; and if $c=c'$, then $c$ is a second common neighbour of $u$ and $u'$ besides $v$ (it is not $v$, which is not adjacent to $w$). The vertices $u_0,c,c'$ are in $N[w]$ and in $N[\lbrace v,u,u'\rbrace]$. So $|N[\lbrace v,u,u',w\rbrace]|\le(q+2)+2(q-1)+(q+1)-3=4q-2$, contrary to (5).

At most three neighbours of $v$ are not typical: $u_0$, one neighbour of $u_0$, and one $u$ with $r_v(u)=q$. So at least $q-2$ of the $q+1$ neighbours of $v$ are typical, and at least $q-1$ if the edge $vu_0$ is in no triangle.

**Step 6: $A$ contains no edge.** Let $w,a\in A$ be adjacent. By Step 4(b) $a$ has at least $q-2\ge2$ neighbours in $B$. Let $v,v'$ be two of them. By Step 4(a) $v$ is not adjacent to $w$ and the edge $va$ is in no triangle. So by Step 5 with $u_0=a$ at least $q-2$ neighbours of $v$ other than $a$ are in $F(w)$. The same holds for $v'$. Since $a$ is the only common neighbour of $v$ and $v'$, we get $|F(w)|\ge2(q-2)\ge4$, contrary to Step 4(c).

Now Step 4(c) gives $|F(w)|=1$ for all $w\in A$.

**Step 7: $A$ is empty.** Let $w\in A$. First, every vertex $x\ne w$ that has a common neighbour $b$ with $w$ is in $A$. Suppose $x\in B$. By Step 4(a) $x$ is not adjacent to $w$. If the edge $xb$ is in no triangle, then $|F(w)|\ge q-2\ge2$ by Step 5, a contradiction. If $xby$ is a triangle, then $y\in B$ and $y$ is not adjacent to $w$ by Step 4(a). By Step 5 both $x$ and $y$ have at least $q-3\ge1$ neighbours other than $b$ in $F(w)$. These are different vertices, since $b$ is the only common neighbour of $x$ and $y$. So $|F(w)|\ge2$, a contradiction.

Second, let $b\in N(w)$, let $a\ne w$ be another neighbour of $b$, and let $x$ be one of the $q-1$ neighbours of $a$ other than $b$. We have shown that $a\in A$. By Step 6 $x\in B$, so $x\ne w$ and $x$ has no common neighbour with $w$. Also $x$ is not adjacent to $w$, since otherwise $a$ and $w$ have the common neighbours $b$ and $x$. So $x\in F(w)$ and $|F(w)|\ge q-1$, a contradiction.

**Step 8: the end.** All vertices have degree $q+1$. If $r_v(u)=q-1$, the edge $vu$ is in a triangle. So by Step 2 every vertex $v$ has at most one neighbour $u$ such that the edge $vu$ is in no triangle.

Claim. Let $xyc$ and $zww'$ be triangles such that no vertex of the first is equal or adjacent to a vertex of the second, except possibly $c$ to $w'$. Then one of $x,y$ has no common neighbour with one of $z,w$.

Suppose that each of $x,y$ has a common neighbour with each of $z,w$. The only common neighbour of $x$ and $y$ is $c$, which is not adjacent to $z$ or $w$. The only common neighbour of $z$ and $w$ is $w'$, which is not adjacent to $x$ or $y$. So the four common neighbours are different. The sets $N[x]$ and $N[y]$ have the common elements $x,y,c$, so $|N[x]\cup N[y]|\le2(q+2)-3=2q+1$. In the same way $|N[z]\cup N[w]|\le2q+1$. So $|N[\lbrace x,y,z,w\rbrace]|\le2(2q+1)-4=4q-2$, contrary to (5). This proves the claim.

Now fix a triangle $xyc$. We have $|N[\lbrace x,y,c\rbrace]|=(q+2)+2(q-1)=3q$. For a vertex $z$ outside this set let $x',y',c'$ be the common neighbours of $z$ with $x,y,c$, as far as they exist. A neighbour of $z$ other than $x'$ is not adjacent to $x$, and in the same way for $y$ and $c$.

Case $q\ge5$. By Step 2 the set $F=F(x)\cup F(y)$ has at most two elements. Since $3q+2+2(q+1)=5q+4<N$, there is a vertex $z$ outside $N[\lbrace x,y,c\rbrace]\cup F$ that is not adjacent to a vertex of $F$. Then $x'$ and $y'$ exist. At most five neighbours $w$ of $z$ have one of the following properties: $w\in\lbrace x',y'\rbrace$; $w$ is adjacent to $x'$ or to $y'$ (by Lemma 1(a) $x'$ and $y'$ have at most one neighbour each in $N(z)$); the edge $zw$ is in no triangle. Since $z$ has $q+1\ge6$ neighbours, there is a triangle $zww'$ with $w,w'\notin\lbrace x',y'\rbrace$. One of $w,w'$ is not $c'$; let it be $w$. Then the two triangles satisfy the assumption of the claim. By the choice of $z$ neither $z$ nor $w$ is in $F$, so each of $x,y$ has a common neighbour with each of $z,w$. This contradicts the claim.

Case $q=4$. Every vertex $v$ has five neighbours. Those that are in a triangle with $v$ come in pairs. So exactly one neighbour $u$ has $r_v(u)=4$, and (6) gives $|F(v)|=0$. Let $z$ be one of the $22-12$ vertices outside $N[\lbrace x,y,c\rbrace]$. Then $x',y',c'$ exist, and they are different, because the only common neighbour of two of $x,y,c$ is the third one, which is not adjacent to $z$. Let $w$ be one of the four neighbours of $z$ in a triangle $zww'$, and suppose $w\notin\lbrace x',y',c'\rbrace$. Then $w$ is adjacent to none of $x,y,c$. At most one of $x',y',c'$ is $w'$. The vertices $x,y,c$ play the same role up to now, so we may name them such that $w'\notin\lbrace x',y'\rbrace$ (if $w'=x'$, take the triangle $ycx$ instead of $xyc$, so that $x$ becomes the third vertex). Then only $c$ can be equal or adjacent to $w'$, and the two triangles satisfy the assumption of the claim. Since $|F(x)|=|F(y)|=0$, each of $x,y$ has a common neighbour with each of $z,w$. This contradicts the claim. So all four neighbours are in $\lbrace x',y',c'\rbrace$, a contradiction. This proves Theorem D for $q\ge4$.

**The case $q=3$.** Now $N=14$ and $n=4$, and (5) says $|N[T]|\ge11$ for every set $T$ of four vertices. Step 1 holds for $q=3$ too, so all degrees are at most 4 and all $r_v(u)\le3$. For a vertex $v$ and $u\in N(v)$ let $R_u=N(u)\setminus N[v]$. A vertex $x\ne u$ has at most one neighbour in $R_u$.

(a) Let $\deg(v)=4$. Then $r_v(u)\ge2$ for all $u\in N(v)$. By (7) any three of the four values have sum at least 6, by (6) all four have sum at most 9. Suppose $r_v(a)\le1$. Of the other three neighbours let $b$ be one with the smallest value, and let $c,e$ be the remaining two. If $r_v(a)+r_v(b)\ge4$, then $r_v(a)=1$ and $r_v(b)=3$, so $r_v(c)=r_v(e)=3$ too, and the sum is 10, a contradiction. So $r_v(a)+r_v(b)\le3$. The sum of $r_v(a),r_v(b),r_v(c)$ is at least 6, and so is the sum of $r_v(a),r_v(b),r_v(e)$. Hence $r_v(c)=r_v(e)=3$ and $r_v(a)+r_v(b)=3$. All four values have sum 9, so $F(v)$ is empty by (6), and $r_v(b)\ge2$. Let $w\in R_b$. All neighbours of $w$ are in $N[v]\cup R_a\cup R_b\cup R_c\cup R_e$, at most one is in $R_c$ and at most one in $R_e$. So $|N[\lbrace v,a,b,w\rbrace]|\le5+3+2=10$, contrary to (5). It follows that the neighbours of a vertex of degree 4 have degree at least 3.

(b) All degrees are 3 or 4. Suppose $\deg(v)\le2$. By (a) the neighbours of $v$ have degree at most 3. In each case we find four vertices that contradict (5).

* $N(v)=\lbrace a,b\rbrace$. Then $r_v(a),r_v(b)\le2$. If $R_a\cup R_b$ contains a vertex $w$, then $|N[\lbrace v,a,b,w\rbrace]|\le3+4+3$. If not, then $|N[\lbrace v,a,b,w\rbrace]|\le3+5$ for every $w\notin N[v]$.
* $N(v)=\lbrace u\rbrace$ and $N(u)=\lbrace v,y,z\rbrace$. Then $|N[\lbrace v,u,y,z\rbrace]|\le4+3+3$.
* $N(v)=\lbrace u\rbrace$ and $N(u)\subseteq\lbrace v,a\rbrace$ with $a\ne u,v$. If $a$ has a neighbour $b\ne u,v$, then $|N[a]\cup N[b]|\le5+5-2$ and $|N[\lbrace v,u,a,b\rbrace]|\le2+8$. If not, then $|N[\lbrace v,u,a,b\rbrace]|\le3+5$ for every other vertex $b$.
* $N(v)=\varnothing$. If $\deg(x)=4$ for some $x$, then by (a) and (6) the values $r_x$ are at least 2 with sum at most 9, so $r_x(y)+r_x(z)\le4$ for two neighbours $y,z$ of $x$, and $|N[\lbrace v,x,y,z\rbrace]|\le1+5+4$. If all degrees are at most 3 and some $x$ has two neighbours $y,z$, then $|N[\lbrace v,x,y,z\rbrace]|\le1+4+2+2$. If all degrees are at most 1, four vertices cover at most 8.

As in Step 4(a) a vertex $w$ of degree 3 is in no triangle: if $wab$ is a triangle and $\deg(a)=4$, then $\deg(w)=2+r_a(w)\ge4$; if $\deg(a)=\deg(b)=3$, then $r_w(a)=r_w(b)=1$, and $1+1+3<7$ contradicts (7).

(c) Let $\deg(v)=4$. Then $r_v(u)=2$ for all $u\in N(v)$, and $|F(v)|=1$. Suppose $r_v(u)=3$. By (a) and (6) the other neighbours $b,c,e$ have the value 2, and $F(v)$ is empty. Let $Y=R_b\cup R_c\cup R_e$. This set has 6 elements, and each of them has at most one neighbour in $R_u$. So there are at most 6 edges between $R_u$ and $Y$. Let $a\in R_u$. Since $|N[\lbrace v,c,e\rbrace]|=5+2+2=9$, (5) shows that $N[a]$ has at least two elements outside this set, one of them different from $a$. So $a$ has a neighbour in $R_u\cup R_b$, and in the same way one in $R_u\cup R_c$ and one in $R_u\cup R_e$. If $a$ has no neighbour in $R_u$, then it has three neighbours in $Y$. If $a$ has a neighbour in $R_u$, it has only one, $a$ is in a triangle with $u$, so $\deg(a)=4$, and the two neighbours of $a$ other than these two are in $Y$. The set $R_u$ has three elements, and its inner edges form a matching. So at least one $a\in R_u$ has no neighbour in $R_u$, and there are at least $3+2+2=7$ edges between $R_u$ and $Y$, a contradiction.

(d) Let $\deg(v)=4$. Then every vertex at distance 2 from $v$ has degree 4. Let $w\in R_u$ with $u\in N(v)$, and suppose $N(w)=\lbrace u,y,y'\rbrace$. For every other neighbour $x$ of $v$ we have $|N[\lbrace v,u,x\rbrace]|=9$ by (c), so (5) shows that $N[w]$ has at least two elements outside $N[\lbrace v,u,x\rbrace]$. As $w$ and $u$ are inside, these are $y$ and $y'$. So $y$ and $y'$ are not in $N[v]$, not in $R_u$ and not in $R_x$ for any $x$. Hence $y,y'\in F(v)$, contrary to $|F(v)|=1$.

(e) All degrees are 4. Suppose $\deg(w)=3$. By (d) every vertex at distance 2 from $w$ has degree 3. If all neighbours of $w$ had degree 3, the values $r_w$ would be at most 2, contrary to (7). So $w$ has a neighbour $b$ of degree 4. The other neighbours of $b$ are at distance 2 from $w$, since $w$ is in no triangle. So all neighbours $a$ of $b$ have degree 3, and as $a$ is in no triangle, the neighbours of $a$ other than $b$ are at distance 2 from $b$ and have degree 4 by (d). In particular all neighbours of $w$ have degree 4, so (6) gives $|F(w)|=13-3-9=1$. Let $a\ne w$ be a neighbour of $b$, and let $y$ be one of its two neighbours other than $b$. Then $\deg(y)=4$. So $y\ne w$ and $y$ is not at distance 2 from $w$, and $y$ is not adjacent to $w$, since otherwise $a$ and $w$ have two common neighbours. So $y\in F(w)$ for two vertices $y$, a contradiction.

(f) By (c) and (e) every edge $vu$ has $\deg(u)=4=1+m+2$, so it is in a triangle, and in only one. So the 28 edges of $G$ can be split into triangles. But 28 is not divisible by 3. ∎

## 7. $K_{m,n}$: proof of Theorem E

Let $m\ge2$ and $n=q^2-(m-1)q+\binom{m-1}2+1$.

**Lower bound** [HM96]. Let $q$ be a prime power. The vertices are the $q^2+q+1$ points of $PG(2,q)$, different orthogonal points are adjacent. There is no $C_4$. Any $m$ points are orthogonal to at least $m(q+1)-\binom m2$ points altogether, since two different points have only one common orthogonal point. So $m$ vertices have at most $q^2+q+1-m(q+1)+\binom m2=n-1$ common non-neighbours.

**Upper bound.** Let $N=q^2+q+2$ and let $G$ be a graph on $N$ vertices without $C_4$. Two different vertices have at most one common neighbour, and the neighbours of a vertex induce a matching. $N[v]$ is the closed neighbourhood of $v$, and $N[T]$ is the union of the $N[t]$ with $t\in T$. Put

$$g(k)=k(q+1)-\binom k2,\qquad g(k+1)-g(k)=q+1-k,\qquad g(k+2)-g(k)=2q+1-2k.$$

A set $T$ of vertices is *good* if $|N[T]|\le g(|T|)$. Since $N-g(m)=n$, a good set with $m$ elements gives a $K_{m,n}$ in the complement. **Suppose that there is no good set with $m$ elements.** Put $e(v)=\deg(v)-q-1$.

**Step 1: the sum of all $e(v)$ is at least $-\frac32m^2q$, and $e(v)\ge-m$ for all but at most $m-1$ vertices.** Let $T$ be a good set with the largest number $k$ of elements among the good sets with fewer than $m$ elements (the empty set is good). Let $U=N[T]$ and $s=g(k)-|U|\ge0$. If $x\notin T$, then $T\cup\lbrace x\rbrace$ is not good, so

$$|N[x]\setminus U|\ge g(k+1)+1-|U|=q+2-k+s.\qquad(a)$$

So $\deg(x)+1\ge q+2-k$ and $e(x)\ge-k$ for $x\notin T$. Count the pairs $(x,w)$ with $x\notin T$, $w\notin U$, $w\in N[x]$. If $w\notin U$, then $N[w]$ contains no element of $T$. So

$$\sum_{w\notin U}(\deg(w)+1)=\sum_{x\notin T}|N[x]\setminus U|\ge(N-k)(q+2-k+s).$$

Subtract $(q+2)(N-|U|)=(q+2)(N-g(k)+s)$. As $N-k\ge q+2$, the terms with $s$ have a sum $\ge0$, and

$$\sum_{w\notin U}e(w)\ge(q+2)(g(k)-k)-k(N-k)=k(q-1)-q\binom k2.$$

The set $U\setminus T$ has at most $g(k)-k\le kq$ elements, each with $e\ge-k$. The $k$ elements of $T$ have $e\ge-(q+1)$. Hence

$$\sum_ve(v)\ge k(q-1)-q\tfrac{k(k-1)}2-k^2q-k(q+1)\ge-\tfrac32k^2q\ge-\tfrac32m^2q.$$

**Step 2: pairs without a common neighbour.** Let $P$ be the number of pairs of different vertices without a common neighbour, and let $E=-\sum e(v)\le\frac32m^2q$. Every pair has at most one common neighbour, so $\sum_v\deg(v)(\deg(v)-1)=N(N-1)-2P$. Since $\deg(v)(\deg(v)-1)=q(q+1)+(2q+1)e(v)+e(v)^2$ and $N(N-1)-Nq(q+1)=N$,

$$\sum_ve(v)^2+2P=N+(2q+1)E\le4m^2q^2.\qquad(b)$$

In particular $\sum e(v)\le N/(2q+1)\le q$.

**Step 3: all degrees are less than $2q$.** Every vertex $w\ne v$ is adjacent to at most one neighbour of $v$. So $\sum_{u\in N(v)}(\deg(u)-1)\le N-1$. By Step 1 all but at most $m$ terms are at least $q-m$. So $(\deg(v)-m)(q-m)\le q^2+q+1$. If $\deg(v)\ge2q$, the left side is at least $2q^2-3mq+m^2$, which is larger.

**Step 4: usable edges.** Let $Z$ be the set of the vertices $t$ such that at least $q$ vertices $x\ne t$ have no common neighbour with $t$. Then $q|Z|\le2P$ and $|Z|\le4m^2q$. Call an edge $xy$ *usable* if it is in a triangle, $x,y\notin Z$ and $e(x)+e(y)\le0$. We show that there are at least $q^3/(10m)$ usable edges.

Let $\mathcal E$ be the set of edges. By Step 1 $2|\mathcal E|=N(q+1)-E\ge q^3$. By (b)

$$\sum_{xy\in\mathcal E}(e(x)+e(y))=\sum_v\deg(v)\cdot e(v)=(q+1)\sum_ve(v)+\sum_ve(v)^2\le-(q+1)E+N+(2q+1)E=N+qE\le2m^2q^2.$$

At most $2mq$ edges have an end in $T$, and for them $e(x)+e(y)\ge-2(q+1)$. For the other edges $e(x)+e(y)\ge-2m$. Let $h$ be the number of edges with $e(x)+e(y)\ge1$ and $\ell$ the number of edges with $e(x)+e(y)\le0$ and without an end in $T$. Then $h+\ell+2mq\ge q^3/2$ and $h-2m\ell-2(q+1)2mq\le2m^2q^2$. So

$$(2m+1)\ell\ge\tfrac12q^3-2m^2q^2-4mq(q+1)-2mq\ge\tfrac12q^3-5m^2q^2\ge\tfrac{39}{80}q^3,$$

and $\ell\ge q^3/(6m)$. The ends of an edge in no triangle have no common neighbour, so there are at most $P\le2m^2q^2$ such edges. At most $2q|Z|\le8m^2q^2$ edges have an end in $Z$. So at least $q^3/(6m)-10m^2q^2\ge q^3/(6m)-q^3/(20m)\ge q^3/(10m)$ edges are usable.

**Step 5: extension.** Let $S$ be a good set with $\kappa\le m-2$ elements and $S\cap Z=\varnothing$. Then there is a usable edge $xy$ such that $S\cup\lbrace x,y\rbrace$ is a good set with $\kappa+2$ elements. (It does not meet $Z$ either.)

Let $W=N[S]$, so $|W|\le g(\kappa)\le m(q+1)$. A usable edge $xy$ in the triangle $xyz$ is *blocked* if

* $x\in W$ or $y\in W$: at most $2q\cdot m(q+1)$ edges;
* $z\in W$: at most $q\cdot m(q+1)$ edges, since $N(z)$ induces a matching with fewer than $q$ edges;
* $x$ or $y$ has no common neighbour with some $t\in S$: at most $2q\cdot mq$ edges, since $t\notin Z$;
* $x$ or $y$ is adjacent to a common neighbour of two elements of $S$: at most $2q\cdot2q\binom m2$ edges.

These are at most $3mq(q+1)+2mq^2+2m(m-1)q^2\le4m^2q^2$ edges, fewer than $q^3/(10m)$. So there is a usable edge $xy$ that is not blocked. The vertex $x\notin W$ has a common neighbour with every $t\in S$. These are $\kappa$ different vertices, because $x$ is not adjacent to a common neighbour of two elements of $S$ (the last kind of blocked edges), and they are in $W\cap N[x]$. The same holds for $y$. A vertex in both lists is a common neighbour of $x$ and $y$, so it is $z$, but $z\notin W$. So $|W\cap(N[x]\cup N[y])|\ge2\kappa$. Since $N[x]\cap N[y]=\lbrace x,y,z\rbrace$, we have $|N[x]\cup N[y]|=2(q+2)+e(x)+e(y)-3\le2q+1$. Hence $|N[S\cup\lbrace x,y\rbrace]|\le g(\kappa)+2q+1-2\kappa=g(\kappa+2)$.

**Step 6: the end.** If $m$ is even, start with $S=\varnothing$ and apply Step 5 $m/2$ times. This gives a good set with $m$ elements, a contradiction.

Let $m\ge3$ be odd. It is enough to find a good set with one or three elements that does not meet $Z$; then Step 5 leads to $m$ elements. If there is a vertex $v\notin Z$ with $e(v)\le-1$, then $\lbrace v\rbrace$ is good. Suppose that $e(v)\ge0$ for all $v\notin Z$. Let $H=\lbrace v:e(v)\ge1\rbrace$. By Steps 1 and 2

$$|H|\le\sum_{v\in H}e(v)=\sum_ve(v)-\sum_{e(v)<0}e(v)\le q+m|Z|+m(q+1)\le5m^3q.$$

At most $2q(|H|+|Z|)$ edges have an end in $H\cup Z$. At most $q(|H|+|Z|)$ edges are in a triangle whose third vertex is in $H\cup Z$. At most $2m^2q^2$ edges are in no triangle. These are at most $3q(5m^3q+4m^2q)+2m^2q^2\le20m^3q^2\le q^3/10$ edges, fewer than $|\mathcal E|$. So there is a triangle $xyz$ without a vertex in $H\cup Z$. Its vertices have degree $q+1$, and $|N[\lbrace x,y,z\rbrace]|=3+3(q-1)=3q=g(3)$. So $\lbrace x,y,z\rbrace$ is good. ∎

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

**Step 4: there are no exceptional vertices.** Let $v$ be exceptional, $vu$ a very good edge, and let $b$ be the common neighbour of $v$ and $u$ if there is one. We have $a=q-3$ and $N=q^2+2q-1$. By Step 3 $r_v(u)\ge q-3$ (by (F3) $\varepsilon\ge-2$), so $q-2\le d(u)\le q$. By (F3) for $u$, $\sum r_u\ge\frac{d(u)}3(4q-2-d(u))$, and (F1) gives $f(u)\le3q$. Let $S=N[v]\cup N[u]\cup F(u)\cup N[b]$. Then $|S|\le2q+3q+q+2<N$. Let $x\notin S$. Since $F(v)=\varnothing$, $x$ has common neighbours $x_v$ with $v$ and $x_u$ with $u$, and $x_v\ne x_u$ since $x$ is not adjacent to $b$. So $N[\lbrace v,u\rbrace]$ and $N[x]$ have the two different elements $x_v,x_u$ in common.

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

$$|N[X_1\cup\dots\cup X_r]|\le\sum_i|N[X_i]|-\sum_{i<j}|X_i||X_j|.\qquad(\mathrm{G3})$$

(The new set $N[X_i]$ meets the union of the previous sets $N[X_j]$ in at least $\sum_{j<i}|X_i||X_j|$ vertices.)

**Step 3: edges inside a set.** Let $L$ be a set of $\lambda N$ vertices. Then the number of edges inside $L$ is $e(L)=\frac12\lambda^2N^{3/2}+o(N^{3/2})$, uniformly in $L$. Indeed let $a(x)=|N(x)\cap L|$. Then $\sum_xa(x)=\sum_{y\in L}d(y)=\lambda N^{3/2}+O(N)$, and $\sum_xa(x)^2$ is the number of triples $(x,y,y')$ with $y,y'\in L\cap N(x)$, at most $|L|^2+\sum_{y\in L}d(y)=\lambda^2N^2+O(N^{3/2})$. So $\sum_x(a(x)-\lambda\sqrt N)^2=O(N^{3/2})$. By Cauchy's inequality $\sum_{x\in L}|a(x)-\lambda\sqrt N|=O(N^{5/4})$, and $2e(L)=\sum_{x\in L}a(x)=\lambda^2N^{3/2}+O(N^{5/4})$.

**Step 4: triangles and the average degree.** Let $\theta|E|$ be the number of edges that are in a triangle. If $P$ is the number of pairs of vertices without a common neighbour, then $P\ge(1-\theta)|E|$ and $\sum_vd(v)(d(v)-1)=N(N-1)-2P$. So $N\bar d^2\le\sum_vd(v)^2\le N(N-1)+2\theta|E|=N(N-1)+\theta N\bar d$ and

$$\bar d\le\sqrt N+\tfrac\theta2.\qquad(\mathrm{G4})$$

**Step 5: light edges.** For an edge $xy$ let $w(xy)=|N[x]\cup N[y]|$. This is $d(x)+d(y)-\tau(xy)$, where $\tau(xy)=1$ if $xy$ is in a triangle and $\tau(xy)=0$ if not. Claim: for every $\eta>0$ there is $c>0$ such that for large $N$ at least $cN^{3/2}$ edges satisfy $w(xy)\le2\sqrt N+\eta$.

Suppose that there are fewer than $cN^{3/2}$ such edges, and let $W$ be the smallest integer larger than $2\sqrt N+\eta$. In the following $\kappa_1,\kappa_2,\dots$ are positive numbers that tend to $0$ with $c$ (for fixed $m,\varepsilon,\eta$) as soon as $N$ is large enough for $c$. Let $L$ be the set of the vertices with $d(v)<W/2$. Every edge inside $L$ has $w<W$. So Step 3 gives $|L|\le\kappa_1N$. The other vertices have degree at least $D=\lceil W/2\rceil$. Let $\Phi$ be the set of the vertices of degree $D$, and let $\psi N$ be the number of vertices of degree at least $D+1$. By Step 1

$$\bar d\ge D+\psi-\kappa_2.$$

If $W$ is odd, then $D=\frac{W+1}2>\sqrt N+\frac12+\frac\eta2$, and this contradicts (G1) if $c$ is small. Let $W$ be even. Then $D=\frac W2>\sqrt N+\frac\eta2$. An edge inside $\Phi$ that is in a triangle has $w=2D-1<W$. So there are fewer than $cN^{3/2}$ of them, and by Step 3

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

## 10. The formal proof

All results above are proved in Lean 4.36.0 with Mathlib v4.36.0. The main statements are

```lean
/-- the least N such that every graph G on N vertices contains H₁, or its complement contains H₂ -/
noncomputable def graphRamsey {W₁ W₂ : Type*} (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) : ℕ :=
  sInf {N | ∀ G : SimpleGraph (Fin N), H₁ ⊑ G ∨ H₂ ⊑ Gᶜ}

/-- G is d-regular and has no triangles and no 4-cycles -/
def IsRegularGirth5 {N : ℕ} (d : ℕ) (G : SimpleGraph (Fin N)) : Prop :=
  (∀ v, (G.neighborSet v).ncard = d) ∧
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) ∧
    (∀ a b c d, a ≠ c → b ≠ d → G.Adj a b → G.Adj b c → G.Adj c d → ¬ G.Adj d a)

/-- such a graph on N vertices exists -/
def RegularGirth5 (d N : ℕ) : Prop := ∃ G : SimpleGraph (Fin N), IsRegularGirth5 d G

-- Theorem A
theorem simpleGraph_good_iff_regular (p s : ℕ) (hp : 2 ≤ p) (hs : s + 1 ≤ 2 * p)
    (hpar : s + 1 = 2 * p → p % 2 = 0) (G : SimpleGraph (Fin (p ^ 2 + p + 2 + s))) :
    (¬ cycleGraph 4 ⊑ G ∧ ¬ completeBipartiteGraph (Fin 3) (Fin ((p - 1) ^ 2 + s)) ⊑ Gᶜ)
      ↔ IsRegularGirth5 (p + 1) G

-- Corollary 2, odd case
theorem graphRamsey_C4_K3 (q : ℕ) (hq : IsPrimePow q) (hodd : Odd q) :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 3) (Fin ((q - 1) ^ 2)))
      = q ^ 2 + q - 1

-- Theorem D
theorem graphRamsey_C4_K4_all (q : ℕ) (hq : IsPrimePow q) (h3 : 3 ≤ q) :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 4) (Fin (q ^ 2 - 3 * q + 4)))
      = q ^ 2 + q + 2

-- Theorem D in the notation of [HM96], with p for their q
theorem harborth_mengersen_equality_all (p : ℕ) (hp : 2 ≤ p) (hq : IsPrimePow (p + 1)) :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 4) (Fin ((p - 1) ^ 2 + (p + 1))))
      = (p - 1) ^ 2 + (p + 1) + 4 * p + 2

-- Theorem E
theorem graphRamsey_C4_Kmn (m q n : ℕ) (hm : 2 ≤ m) (hpp : IsPrimePow q) (hq : 200 * m ^ 3 ≤ q)
    (hn : n + (m - 1) * q = q ^ 2 + (m - 1).choose 2 + 1) :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin m) (Fin n)) = q ^ 2 + q + 2

-- from Corollary 3
theorem graphRamsey_C4_K3_3081 :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 3) (Fin 3081)) = 3251
      ↔ MooreExists 57

-- Theorem F, with n = (p - 1)^2 + s, so p is the square root of n, rounded up
theorem forces_C4_K4_low (n p s : ℕ) (hp : 5 ≤ p) (h1 : 1 ≤ s) (hs : s + 1 ≤ p) (hn : n = (p - 1) ^ 2 + s) :
    Forces (cycleGraph 4) (completeBipartiteGraph (Fin 4) (Fin n)) (n + 4 * p)
theorem forces_C4_K4_high (n p s : ℕ) (hp : 33 ≤ p) (h1 : p ≤ s) (hs : s + 1 ≤ 2 * p) (hn : n = (p - 1) ^ 2 + s) :
    Forces (cycleGraph 4) (completeBipartiteGraph (Fin 4) (Fin n)) (n + 4 * p + 2)
theorem graphRamsey_C4_K4_27 :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 4) (Fin 27)) = 51
```

**Table 3.** All statements of the paper and their names in Lean.

| In the text | In Lean |
|---|---|
| Theorem A | `simpleGraph_good_iff_regular` |
| Corollary 1 | `graphRamsey_eq_HM_iff`; the second sentence is `arrows_of_parity`, the second bound in (1) is `arrows_HM` |
| Theorem B | `not_arrows_lower` |
| Corollary 2 | `graphRamsey_C4_K3`, `graphRamsey_C4_K3_even` |
| Theorem C | `good_iff_moore_minus_vertex`; as a statement on existence `simpleGraph_iff_moore` |
| Corollary 3, $p\notin\lbrace 6,56\rbrace$ | `graphRamsey_C4_K3_le_sq` |
| Corollary 3, $p=6$ and $p=56$ | `graphRamsey_C4_K3_31`; `graphRamsey_C4_K3_3081`, and $\le3249$ if there is no Moore graph of degree 57: `ramsey_le_of_no_moore` for $q=56$ |
| Corollary 4 | `graphRamsey_C4_K3_13`, `graphRamsey_C4_K3_24`, `graphRamsey_C4_K3_32` |
| Theorem D | `graphRamsey_C4_K4_all`, in the notation of [HM96] `harborth_mengersen_equality_all`; the upper bound for every integer $q\ge3$ is `forces_C4_K4_all`, the lower bound, for all $K_{m,n}$, is `not_forces_C4_Kmn`; the names without `_all` are the statements for $q\ge4$ |
| Theorem E | `graphRamsey_C4_Kmn`, with $n$ written out `graphRamsey_C4_Kmn_explicit`; the upper bound for every integer $q\ge200m^3$ is `forces_C4_Kmn` |
| Theorem F | (a) `forces_C4_K4_low`, (b) `forces_C4_K4_high`; $R(C_4,K_{4,27})=51$: `graphRamsey_C4_K4_27` |
| Remark (i) | `ramsey_3`, `ramsey_9` |
| Hoffman–Singleton theorem | `MooreExists.degree` |

Everything here except `graphRamsey`, `Forces`, `IsRegularGirth5`, `RegularGirth5` and `MooreExists` is defined in Mathlib; `Forces H₁ H₂ N` is the condition in `graphRamsey`; `H ⊑ G` means that `G` contains a copy of `H`, not necessarily induced, and `MooreExists d` is `RegularGirth5 d (d ^ 2 + 1)`. The infimum of the empty set of natural numbers is 0 in Lean, but the right-hand sides are positive, so the sets are not empty. Some statements use `Arrows N n`, which spells out with quantifiers that every graph on $N$ vertices contains a $C_4$ or has a $K_{3,n}$ in its complement; `arrows_iff_simpleGraph` proves that this is the condition in `graphRamsey`. `arrows_iff_le` gives Corollary 2 without the infimum: `Arrows N ((q - 1) ^ 2)` holds exactly when $N\ge q^2+q-1$. The formal Theorem A and Corollary 1 hold for all $s\le2p-1$: for $s<p$ both sides of each equivalence are false.

**Table 4.** The source files in `lean/`, about 9,700 lines. All names begin with `RamseyC4K3_`.

| Files | Content |
|---|---|
| `Defs`, `Local` | the definitions with quantifiers, monotonicity; Lemma 1, the handshake lemma |
| `UpperRegular`, `UpperHarborthMengersen`, `Sharp` | Section 3: Theorem A, the second bound in (1), Corollary 1 |
| `LowerField`, `LowerPlane`, `LowerCount`, `Main` | Section 4: Lemmas 3 and 4, Theorem B, Corollary 2 |
| `Moore...` | Section 5: Theorem C, the Hoffman–Singleton theorem and graph, Corollary 3 |
| `K4Base`, `K4Upper`, `K4Main`, `K4Three` | Section 6: Steps 1 to 3, Steps 4 to 8, Theorem D for $q\ge4$, the case $q=3$ |
| `KmnBase`, `KmnUpper`, `KmnMain` | Section 7: Steps 1 to 4, Steps 5 and 6, Theorem E |
| `K4FBase`, `K4FLow`, `K4FHigh`, `K4FHighSum`, `K4FHoffmanSingleton`, `K4FMain` | Section 8: preparations, (a), Steps 1 to 5 of (b), Step 6 of (b), the value 51, Theorem F |
| `Values`, `MooreValues`, `Graph` | Corollary 4; the statements for Mathlib's `SimpleGraph` |

The field with $q$ elements is Mathlib's `GaloisField`, the plane is Mathlib's `ℙ K (Fin 3 → K)` with its instance of a projective plane, and the bound on common orthogonal points is Mathlib's `Configuration.ofField.eq_or_eq_of_orthogonal`. The Hoffman–Singleton theorem has been formalized before by others, for example in the TauCeti library. We include our own proof, by the trace of one idempotent matrix, only to make Corollary 3 unconditional.

*Trust.* The sources contain no `sorry`, `admit`, `native_decide` or `axiom`. `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound` for every theorem. Three kernels accept the proofs: the Lean kernel in a clean build; the Lean kernel again with `leanchecker --fresh`, which replays the whole import closure including Mathlib; and nanoda, an independent kernel written in Rust, on the exported proofs (more than 33,000 declarations). What a reader has to check is that the statements above say what they should.

## 11. Small values found by computer

The values in Table 5 are not theorems of this paper and are not in Lean. The lower bounds are explicit graphs in `points/`, checked by brute force. "Two programs" means that two separately written programs exhausted all cases for the upper bound and that every unsatisfiable formula has a DRAT proof checked by `drat-trim`. **These programs and certificates are not part of this version. They will be released with a later one. Until then the upper bounds marked "two programs" are claims that a reader cannot check.**

**Table 5.** Computed values (new to our knowledge).

| Number | Value | Bound of [HM96] | Lower bound | Upper bound |
|---|---|---|---|---|
| $R(C_4,K_{3,11})$ | 22 | 23 | $R(C_4,K_{3,10})=22$ [Lor06] | two programs |
| $R(C_4,K_{3,14})$ | 26 | 28 | graph on 25 vertices | two programs |
| $R(C_4,K_{3,15})$ | 27 | 29 | graph on 26 vertices | two programs |
| $R(C_4,K_{2,22})$ | 32 | 33 | $R(C_4,K_{2,21})=32$ [HM96] | two programs |
| $R(C_4,K_{2,24})$ | 35 | 35 | graph on 34 vertices | [HM96, Th. 1] |
| $R(C_4,K_{2,25})$ | 36 | 36 | graph on 35 vertices | [HM96, Th. 1] |

**Candidate.** $33\le R(C_4,K_{2,23})\le34$, with a graph on 32 vertices for the lower bound. One program finds no graph on 33 vertices, but its hardest case has no certificate and there is no second program. We do not claim the value 33.

**Not ours.** $R(C_4,K_{1,39})=46$ was found by Waddle [Wad26] and then by Jain [Jai26]. $R(C_4,K_{2,19})=29$ was found by Basmacı [Bas26] and by Stevanović and Stanković [SS26]. We obtained both numbers independently on 22 December 2026, before we knew of these sources, and claim no priority.

*Method.* Let $v$ be a vertex of minimum degree in a good graph. By Lemma 1 its neighbourhood is described by its degree, the matching on $N(v)$ and the numbers $r_i$. The inequalities (2), written out for pairs or triples at $v$, leave a short list of possible neighbourhoods. Each one is a satisfiability problem for the remaining edges, solved by CaDiCaL [BFF24] with a DRAT proof [WHH14]. The second program uses other lemmas, encodings and symmetry breaking and, for $K_{3,n}$, partly generation of the graph outside $N(v)$ with nauty [MP14]. Both programs reproduce known values.

## 12. How to check

```
python3 verify.py             witness graphs and polarity graphs, clean Lean build, statements, axioms
python3 verify.py kernels     the same, then nanoda and leanchecker --fresh (about 10 minutes more)
```

The script needs Python 3.8+ and [elan](https://github.com/leanprover/elan), Lean's version manager. The first run downloads Lean and the prebuilt Mathlib (about 8 GB on disk). It ends with `ALL CHECKS PASSED`. `python3 verify.py points` runs only the part without Lean, in a few seconds. It checks every graph in `points/` from the definition. It also rebuilds the graphs of Section 4 for $q=3,4,5,7,8,9,11$ and finds the largest number of common non-neighbours of three vertices by brute force; it equals $(q-1)^2-1$ each time. For $q\le8$ it does the same for four vertices of the full polarity graph (the lower bound in Theorem D); the number is $q^2-3q+3$.

## 13. Use of AI

The mathematics, the programs, the Lean code and this text were produced on 22 and 23 December 2026 by AI agents built on Anthropic's Claude models. Models of two other families, DeepSeek V4.1 and gpt-oss-120b, read the proofs, the formal statements and this text as hostile referees; every objection was compared with the text or tested by computation. A human set the direction of the work. No human mathematician has refereed the paper. For Theorems A to F and the corollaries the reader does not have to trust any of this: the Lean proofs can be checked by machine, and only the statements in Section 10 need to be read. Theorem G has to be checked by reading Section 9.

## 14. Limitations and open questions

* Theorem G is not in Lean. DeepSeek V4.1 checked its proof step by step and found one place where $\varepsilon$ had to be $\varepsilon/2$; the text is corrected.
* The values in Table 5 are not in Lean. Four of the upper bounds rest on case lists derived by hand and by program.
* The novelty statement is limited to the sources listed in Section 1. Results in this area now appear almost daily.
* Even $q$. Is $R(C_4,K_{3,49})$ equal to 71 or to 72? By the remark after Theorem B it is 72 if there is an 8-regular graph of girth 5 on 71 vertices.
* Odd $q$ that are not prime powers. Corollary 1 gives $R(C_4,K_{3,196})\le239$ for $q=15$. We know no matching lower bound.
* *Between the two bounds.* Theorem C shows that for $s=p$ the value $n+3p+1$ does not occur. For which other $s$ is $R(C_4,K_{3,n})\le n+3p$?
* Small $q$ in Theorem E. For $m=4$ the condition $q\ge200m^3$ can be replaced by $q\ge3$ (Theorem D). For $m\ge5$ and $q<200m^3$ we do not know the value. How small can $q$ be?
* Odd $m$ in Theorem G. Is the constant $m$ or $m+\frac12$, or something between? For $m=3$ Theorem A connects this with regular graphs of girth 5 that have few vertices.
* Can the condition $n\ge1025$ in Theorem F(b) be dropped?

## References

* [Bas26] K. Basmacı. Exact evaluation of the Ramsey number $R(K_{2,2},K_{2,19})=29$ with formal verification in Lean 4. Zenodo, 9 December 2026, doi:10.5281/zenodo.25023491.
* [BFF24] A. Biere, T. Faller, K. Fazekas, M. Fleury, N. Froleyks, F. Pollitt. CaDiCaL 2.0. CAV 2024.
* [Chi26] P. Chittori. The degree-57 Moore graph and Ramsey numbers of the four-cycle versus large stars. Zenodo, 19 December 2026, doi:10.5281/zenodo.25430097.
* [DLLP25] C. Dou, T. Li, Q. Lin, X. Peng. The Ramsey number of the 4-cycle versus a book graph. arXiv:2506.10477 (2025).
* [Dyb12] J. Dybizbański. Ramsey numbers with the cycle $C_4$ (in Polish). Summary of the doctoral thesis, University of Warsaw, mimuw.edu.pl.
* [Dyb13] J. Dybizbański. On some Ramsey numbers of $C_4$ versus $K_{2,n}$. J. Combin. Math. Combin. Comput. 87 (2013) 137–145.
* [ExJa] G. Exoo, R. Jajcay. Dynamic cage survey. Electron. J. Combin., Dynamic Survey DS16.
* [HM96] M. Harborth, I. Mengersen. Some Ramsey numbers for complete bipartite graphs. Australas. J. Combin. 13 (1996) 119–128.
* [HS60] A. J. Hoffman, R. R. Singleton. On Moore graphs with diameters 2 and 3. IBM J. Res. Develop. 4 (1960) 497–504.
* [Jai26] B. Jain. The Ramsey numbers $R(C_4,K_{1,39})=46$ and $R(C_4,K_{1,42})=49$. Zenodo, 7 December 2026, doi:10.5281/zenodo.24956156.
* [LLP23] T. Li, Q. Lin, X. Peng. Ramsey numbers of quadrilateral versus books. J. Graph Theory 103 (2023) 309–322, arXiv:2108.11201.
* [Lor06] R. Lortz. A note on the Ramsey number of $K_{2,2}$ versus $K_{3,n}$. Discrete Math. 306 (2006) 2976–2982.
* [MP14] B. D. McKay, A. Piperno. Practical graph isomorphism, II. J. Symbolic Comput. 60 (2014) 94–112.
* [Par75] T. D. Parsons. Ramsey graphs and block designs, I. Trans. Amer. Math. Soc. 209 (1975) 33–44.
* [Rad26] S. P. Radziszowski. Small Ramsey numbers. Electron. J. Combin., Dynamic Survey DS1, revision 18 (24 April 2026).
* [Rob64] N. Robertson. The smallest graph of girth 5 and valency 4. Bull. Amer. Math. Soc. 70 (1964) 824–825.
* [SS26] D. Stevanović, I. Stanković. Witness colourings for 10 new lower bounds on small Ramsey numbers. Zenodo, version 2, 21 December 2026, doi:10.5281/zenodo.25480691.
* [Wad26] Waddle. Candidate resolutions of $R(C_4,K_{1,39})$ and $R(C_4,K_{1,51})$. github.com/zach7036/c4-star-ramsey, 1 August 2026.
* [WHH14] N. Wetzler, M. J. H. Heule, W. A. Hunt Jr. DRAT-trim: efficient checking and trimming using expressive clausal proofs. SAT 2014.
