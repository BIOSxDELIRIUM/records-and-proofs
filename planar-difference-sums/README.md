# Sums of nonzero elements of a planar difference set

BIOSxDELIRIUM lab, 24 December 2026. An answer to a question of Krasikov and Schönheim (1990).

## The question

Let $D=\lbrace 0,d_1,\dots,d_k\rbrace$ be a planar difference set in $\mathbb Z_v$, $v=k^2+k+1$: every nonzero residue is $d-d'$ for exactly one ordered pair of elements of $D$. Put $D^\ast=D\setminus\lbrace 0\rbrace$, and let $hD^\ast$ be the set of the sums of $h$ elements of $D^\ast$, repetitions allowed. Krasikov and Schönheim [KS90] proved $5D^\ast=\mathbb Z_v$ for $k>2$ and wrote: "We could not decide whether $4D^\ast=\mathbb Z_{k^2+k+1}$ is true". They also conjectured that $0\in3D^\ast$, which Lindström proved [Lin02], and that $3D^\ast=\mathbb Z_v$ for large $k$, "perhaps $k>8$".

## The answer

A planar difference set is *Desarguesian* if the projective plane it generates is Desarguesian. All known planar difference sets are of this kind: they are equivalent to the sets of Singer [Sin38]. By Huang and Schmidt [HS09] every planar difference set with $k<41$ or $k\in\lbrace 121,125,128,169,256,1024\rbrace$ is Desarguesian.

**Theorem 1.** Let $D$ be a Desarguesian planar difference set of order $q$, let $d\in D$ and $g\in\mathbb Z_v$. Then $g$ is a sum of three elements of $D\setminus\lbrace d\rbrace$ in at least $q-5-2\sqrt q$ ordered ways. In particular, if $q\ge13$, then $3(D-d)^\ast=\mathbb Z_v$ for every $d\in D$.

The translates of $D$ that contain $0$ are the sets $D-d$ with $d\in D$, and $h(D-d)^\ast=h(D\setminus\lbrace d\rbrace)-hd$.

**Corollary 2.** Let $D$ be a Desarguesian planar difference set of order $k$.

* (i) $4(D-d)^\ast=\mathbb Z_v$ for every $d\in D$ if and only if $k\ge5$.
* (ii) $3(D-d)^\ast=\mathbb Z_v$ for every $d\in D$ if and only if $k\ge13$.

So the answer to the question is yes for $k\ge5$ and no for $k\le4$, and their guess $k>8$ fails for $k=9$ and $k=11$.

**Corollary 3.** Every planar difference set with $5\le k\le40$, or with $k\in\lbrace 121,125,128,169,256,1024\rbrace$, satisfies $4(D-d)^\ast=\mathbb Z_v$ for every $d\in D$. For $13\le k\le40$ and for these six values also $3(D-d)^\ast=\mathbb Z_v$.

*Proof of the corollaries.* For $k\ge13$ Theorem 1 gives $3(D-d)^\ast=\mathbb Z_v$, and then $4(D-d)^\ast\supseteq3(D-d)^\ast+x=\mathbb Z_v$ for any $x\in(D-d)^\ast$. For $k\le11$ we computed one Singer set of each order (Table 1). All Desarguesian sets of one order are equivalent, that is, of the form $\varphi(D)+c$ with an automorphism $\varphi$ of $\mathbb Z_v$ [HS09, Proposition 5], and the properties in Corollary 2 do not change under equivalence. Corollary 3 follows with [HS09]. ∎

**Table 1.** Singer sets of order $q\le11$; for $13\le q\le64$ (all prime powers) no translate fails. Computed by two separately written programs; `verify.py` is one of them.

| $q$ | $v$ | translates $D-d$ with $3(D-d)^\ast\ne\mathbb Z_v$ | with $4(D-d)^\ast\ne\mathbb Z_v$ |
|---|---|---|---|
| 2 | 7 | 3 of 3 | 3 of 3 |
| 3 | 13 | 4 of 4 | 4 of 4 |
| 4 | 21 | 5 of 5 | 2 of 5 |
| 5 | 31 | 6 of 6 | 0 |
| 7 | 57 | 8 of 8 | 0 |
| 8 | 73 | 9 of 9 | 0 |
| 9 | 91 | 9 of 10 | 0 |
| 11 | 133 | 6 of 12 | 0 |

Examples. $0\notin4D^\ast$ for $D=\lbrace 0,1,3\rbrace$ mod 7, $D=\lbrace 0,1,3,9\rbrace$ mod 13 and $D=\lbrace 0,1,4,14,16\rbrace$ mod 21. For $D=\lbrace 0,1,11,15,31,36,43,65,83,89\rbrace$ mod 91 the set $3D^\ast$ misses 51. For $D=\lbrace 0,1,25,30,40,46,53,96,100,114,122,131\rbrace$ mod 133 the set $3(D-25)^\ast$ misses 33.

## Proof of Theorem 1

Let $K=\mathbb F_q$ and $L=\mathbb F_{q^3}$, let $\mathrm{Tr}$ and $\mathrm{Nm}$ be the trace and the norm from $L$ to $K$, and let $G=L^\ast/K^\ast$, a cyclic group of order $v$. The set $W=\lbrace x\in L:\mathrm{Tr}(x)=0\rbrace$ is a 2-dimensional $K$-subspace, and $\ell=(W\setminus\lbrace 0\rbrace)/K^\ast\subset G$ has $q+1$ elements. Since two different 2-dimensional subspaces of $L$ meet in a 1-dimensional subspace, every element $a\ne1$ of $G$ is $x/y$ for exactly one pair $(x,y)\in\ell^2$, so $\ell$ is a planar difference set of $G$, written multiplicatively [Sin38].

*Sidon property.* For $w\in G$ at most two pairs $(y,z)\in\ell^2$ satisfy $yz=w$. Indeed, if $(y,z)$ and $(y',z')$ are solutions with $y\ne y'$, then $y/y'=z'/z\ne1$, and the uniqueness just stated gives $(y,y')=(z',z)$.

*Reduction.* A Desarguesian planar difference set is $\psi(\ell)+c$ for an isomorphism $\psi:G\to\mathbb Z_v$ and some $c$ [HS09, Proposition 5]. If $d=\psi(p)+c$, the ordered ways of writing $g$ as a sum of three elements of $D\setminus\lbrace d\rbrace$ correspond to the triples $(x,y,z)\in(\ell\setminus\lbrace p\rbrace)^3$ with $xyz=h$, where $h=\psi^{-1}(g-3c)$. So it suffices to show, for $p\in\ell$ and $h\in G$,

$$N_p(h)=\bigl\lvert\lbrace (x,y,z)\in(\ell\setminus\lbrace p\rbrace)^3:xyz=h\rbrace\bigr\rvert\ge q-5-2\sqrt q.\qquad(1)$$

Let $N(h)$ be the same number with $\ell$ in the place of $\ell\setminus\lbrace p\rbrace$.

**Step 1: a curve.** Fix a $K$-basis $w_1,w_2$ of $W$. Then $u=(u_0:u_1)\mapsto x(u)=u_0w_1+u_1w_2$ is a bijection from $\mathbb P^1(K)$ to $\ell$. For $j=0,1,2$ let $X_j(U)=U_0w_1^{q^j}+U_1w_2^{q^j}$, and for a representative $h\in L^\ast$ put

$$\Phi_h(U,S)=hX_1X_2(U)X_1X_2(S)+h^qX_2X_0(U)X_2X_0(S)+h^{q^2}X_0X_1(U)X_0X_1(S),$$

a bihomogeneous polynomial of bidegree $(2,2)$. Raising every coefficient to the power $q$ permutes the three terms cyclically, so the coefficients lie in $K$. For $u,s\in K^2\setminus\lbrace 0\rbrace$ with $x=x(u)$ and $y=x(s)$ we have $X_j(u)=x^{q^j}$, hence

$$\Phi_h(u,s)=\mathrm{Tr}\bigl(hx^{q+q^2}y^{q+q^2}\bigr)=\mathrm{Nm}(x)\mathrm{Nm}(y)\mathrm{Tr}\bigl(h/(xy)\bigr).$$

So $\Phi_h(u,s)=0$ if and only if $z=h/(xy)$ lies in $\ell$. Since $z$ is determined by $x$ and $y$,

$$N(h)=\lvert C_h(K)\rvert,\qquad(2)$$

where $C_h$ is the curve $\Phi_h=0$ in $\mathbb P^1\times\mathbb P^1$.

**Step 2: a normal form.** The matrix with rows $(w_1,w_2)$ and $(w_1^q,w_2^q)$ is invertible, since otherwise $w_2/w_1\in K$. Put $T=(X_0(U),X_1(U))$ and $R=(X_0(S),X_1(S))$. As $\mathrm{Tr}(w_i)=0$, we have $X_2=-(X_0+X_1)$, and

$$\Phi_h=h\Psi,\qquad\Psi=T_1(T_0+T_1)R_1(R_0+R_1)+AT_0(T_0+T_1)R_0(R_0+R_1)+BT_0T_1R_0R_1,$$

with $A=h^{q-1}$ and $B=h^{q^2-1}$. Both are nonzero, and $(A,B)=(1,1)$ if and only if $h\in K^\ast$, that is, $h=1$ in $G$. With $T_0=R_0=1$, $t=T_1$ and $s=R_1$,

$$\psi(t,s)=t^2s^2+t^2s+ts^2+(1+A+B)ts+At+As+A.$$

**Step 3: irreducibility.** Let $(A,B)\ne(1,1)$. We show that $\Psi$ is irreducible over an algebraic closure of $K$. A factor of a bihomogeneous polynomial is bihomogeneous. A factor of bidegree $(a,0)$ with $a\ge1$ would give a point $(\lambda_0:\lambda_1)$ such that $\Psi(\lambda;R)=0$ for all $R$. In $\Psi(\lambda;R)$ the coefficients of $R_0^2$, $R_1^2$ and $R_0R_1$ are $A\lambda_0(\lambda_0+\lambda_1)$, $\lambda_1(\lambda_0+\lambda_1)$ and $\lambda_1(\lambda_0+\lambda_1)+A\lambda_0(\lambda_0+\lambda_1)+B\lambda_0\lambda_1$. If $\lambda_0+\lambda_1\ne0$, the first two force $\lambda_0=\lambda_1=0$. If $\lambda_0+\lambda_1=0$, the third is $-B\lambda_0^2\ne0$. By symmetry there is no factor of bidegree $(0,b)$ either. So a factorisation would have two factors of bidegree $(1,1)$, and $\psi=(ts+at+bs+c)(ts+a't+b's+c')$. Comparing coefficients,

$$a+a'=1,\quad aa'=0,\quad b+b'=1,\quad bb'=0,\quad c+c'+ab'+a'b=1+A+B,\quad ac'+a'c=A,\quad bc'+b'c=A,\quad cc'=A.$$

We may take $a=0$ and $a'=1$; then $c=A$. If $(b,b')=(0,1)$, then $c'=1$ and $B=0$. If $(b,b')=(1,0)$, then $c'=A$, $A^2=A$, so $A=1$, and $2A+1=2+B$ gives $B=1$. Both contradict $(A,B)\ne(1,1)$. Nothing here depends on the characteristic. So for $h\ne1$ the curve $C_h$ is geometrically irreducible of bidegree $(2,2)$ on $\mathbb P^1\times\mathbb P^1$, and its arithmetic genus is $1$.

**Step 4: counting points.** By the theorem of Aubry and Perret [AP96], a geometrically irreducible projective curve over $\mathbb F_q$ of arithmetic genus $1$ has between $q+1-2\sqrt q$ and $q+1+2\sqrt q$ points; for a smooth curve this is Hasse's theorem [Has36]. With (2), $N(h)\ge q+1-2\sqrt q$ for $h\ne1$. For $h=1$ the $q+1$ triples $(x,x^q,x^{q^2})$ with $x\in\ell$ have product $\mathrm{Nm}(x)\in K^\ast$, so $N(1)\ge q+1$.

**Step 5: removing a point.** A triple counted by $N(h)$ but not by $N_p(h)$ has $p$ in one of its three places. For each place the other two entries have a fixed product, so by the Sidon property there are at most two such triples. Hence $N_p(h)\ge N(h)-6\ge q-5-2\sqrt q$. This is positive if and only if $(\sqrt q-1)^2>6$, that is, for $q\ge13$. ∎

For $q=16$ the bound is attained: the smallest value of $N_p(h)$ is $3=16-5-2\sqrt{16}$.

## How to check

```
python3 planar-difference-sums/verify.py
```

runs in a few seconds and ends with `ALL PASS`. For every prime power $q\le64$ it builds the Singer set from the trace in $\mathbb F_{q^3}$, checks that it is a planar difference set, and computes $3(D-d)^\ast$ and $4(D-d)^\ast$ for every $d\in D$ (Table 1). It checks the certificate `points/cert_4fold.json`, which gives for $q=5,7,8,9,11$, every $d\in D$ and every $g$ four elements of $D\setminus\lbrace d\rbrace$ with sum $g$. For $q\le11$ it also checks identity (2) for every $h$, the normal form of Step 2, and, over small fields, the case analysis of Step 3.

## Earlier and related work

Lindström [Lin02] proved $0\in3D^\ast$ for every planar cyclic difference set; we know his note only from its zbMATH review. zbMATH lists no other paper that cites [KS90]. The numbers of representations of a residue as a sum of three elements of a full Singer set were studied in November 2026 for Green's problem 33 on additive bases of order three, for odd $q$ and with a weaker constant, in the pull requests 400, 405 and 407 of the GitHub repository vincentkoc/solved-conjectures [VK26]; they use the same kind of curve, do not remove a point and do not treat this question. If $0\in D$, then $D^\ast$ corresponds to the classes of the elements $\theta+a$, $a\in K$, for some $\theta\in L\setminus K$, so the question is a projective form of the problem of Chung on products of such elements [Chu89, Kat89]. We found no earlier answer to the question of [KS90], but our search was limited to the sources named here.

## What is not proved

* For planar difference sets that are not Desarguesian the question stays open when $k\ge41$. None is known; that every cyclic projective plane is Desarguesian is a well-known conjecture.
* The proof is not formalized in Lean. It uses the theorem of Aubry and Perret, or Hasse's theorem, which we cite.
* The second program for Table 1 is not included.

## Use of AI

The answer, the proof, the programs and this text were produced on 24 December 2026 by AI agents built on Anthropic's Claude models. Models of two other families, DeepSeek V4.1 and gpt-oss-120b, read the proof as hostile referees, in three parts, and accepted it. A human set the direction of the work. No mathematician has refereed it.

## References

* [AP96] Y. Aubry, M. Perret. A Weil theorem for singular curves. In: Arithmetic, Geometry and Coding Theory (Luminy 1993), de Gruyter, 1996, 1–8.
* [Chu89] F. R. K. Chung. Diameters and eigenvalues. J. Amer. Math. Soc. 2 (1989) 187–196.
* [Has36] H. Hasse. Zur Theorie der abstrakten elliptischen Funktionenkörper I–III. J. reine angew. Math. 175 (1936).
* [HS09] Y. Huang, B. Schmidt. Uniqueness of some cyclic projective planes. Des. Codes Cryptogr. 50 (2009) 253–266.
* [Kat89] N. M. Katz. An estimate for character sums. J. Amer. Math. Soc. 2 (1989) 197–200.
* [KS90] I. Krasikov, J. Schönheim. A problem on complete difference sets. Congr. Numer. 76 (1990) 35–42.
* [Lin02] B. Lindström. Note on a problem of Krasikov and Schönheim for planar cyclic difference sets. European J. Combin. 23 (2002) 43–44.
* [Sin38] J. Singer. A theorem in finite projective geometry and some applications to number theory. Trans. Amer. Math. Soc. 43 (1938) 377–385.
* [VK26] vincentkoc/solved-conjectures, pull requests 400, 405 and 407, github.com, November 2026.
