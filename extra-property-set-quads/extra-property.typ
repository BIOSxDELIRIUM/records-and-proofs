#set document(title: "An extra property costs a card", author: "BIOS × Delirium Research Lab")
#let ink=rgb("#122436")
#let dark=rgb("#153956")
#let accent=rgb("#006b64")
#let light=rgb("#e7f3f1")
#let grey=rgb("#536779")
#let linec=rgb("#c3d5dd")
#let sans="Helvetica Neue"
#let serif="Libertinus Serif"
#let label(body)=text(font:sans,size:8.4pt,weight:"bold",tracking:0.45pt,fill:accent,body)
#let rule()=line(length:100%,stroke:0.55pt+linec)
#set page(paper:"a4", margin:(top:23mm,bottom:22mm,left:24mm,right:24mm),
  header:context [#set text(font:sans,size:8.5pt,fill:grey)
    #text(weight:"bold",fill:dark)[BIOS × DELIRIUM] #h(5pt) / #h(5pt) Combinatorics
    #h(1fr) Research note #h(5pt) · #h(5pt) 1 January 2027
    #v(2pt)#rule()],
  footer:context [#rule()#v(3pt)
    #set text(font:sans,size:8.3pt,fill:grey)
    SET, EvenQuads and the price of an extra property #h(1fr) Working paper #h(7pt) / #h(7pt)
    #text(weight:"bold",fill:dark)[#counter(page).display("1") of #counter(page).final().at(0)]])
#set text(font:serif,size:10.4pt,lang:"en",fill:ink)
#set par(justify:true,leading:0.68em,spacing:0.9em)
#set math.equation(numbering:none)
#show math.equation.where(block:true):set block(above:0.75em,below:0.75em)
#show link: set text(fill:accent)
#let sec(t) = block(above:1.45em,below:0.6em)[#text(font:sans,weight:"bold",size:12.5pt,fill:dark,t)]
#let theorem(a,b) = block(width:100%,fill:light,inset:(x:11pt,y:9pt),stroke:(left:2pt+accent),above:10pt,below:11pt)[#text(fill:accent,weight:"bold")[#a] #b]
#let proof(body) = [#text(style:"italic")[Proof.] #body #h(1fr) $square$]
#let run(body)=text(font:"Menlo",size:8.5pt,fill:dark,body)
#let head(..args) = table.header(..args.pos().map(t=>table.cell(fill:dark)[#text(font:sans,weight:"bold",size:9pt,fill:white,t)]))
#set table(stroke:(x:none,y:0.48pt+linec),align:left+horizon,inset:(x:6pt,y:5.2pt))
#show table: set par(justify:false)
#show table: set text(size:10.4pt)

#let F3 = $bb(F)_3$
#let F2 = $bb(F)_2$
#label[COMBINATORICS   /   FINITE GEOMETRY]
#v(6pt)
#text(size:25pt,fill:dark,weight:"semibold")[An extra property\
costs a card]
#v(4pt)
#text(size:13pt,fill:dark)[A sharp bound for the games SET and EvenQuads]
#v(6pt)
#text(font:sans,size:10pt,fill:grey)[BIOS × Delirium Research Lab  ·  Computational mathematics]
#v(8pt)

A card of the game SET is a point of a space over the field with three elements, and a SET is a line: three cards with sum zero. A card of the game EvenQuads is a point of a space over the field with two elements, and a quad consists of four different cards with sum zero. In an earlier note [1] we proved Kaplan's conjecture: the largest number of SETs among $n$ cards does not depend on the number of properties, and a hand that attains it uses no more independent properties than necessary. Here we determine how much is lost by using more of them. A hand of $n$ cards in which more properties vary independently than necessary contains at most as many SETs as the best hand of $n-1$ cards. The same holds for quads in EvenQuads. This was conjectured by Byrapuram et al. [3]. It follows that the hands with the largest number of quads are unique up to symmetry. Both bounds are best possible. Theorem 1 and Corollary 2 have been verified in Lean 4.

#sec[1. The result]

Let $p$ be 2 or 3. For $n$ different points of $bb(F)_p^d$ we count for $p=3$ the _lines_, the sets of three points with sum zero, and for $p=2$ the _quads_, the sets of four points with sum zero. Let $f(n)$ be the largest number of lines among $n$ points of $bb(F)_3^d$ and $q(n)$ the largest number of quads among $n$ points of $bb(F)_2^d$. These numbers do not depend on $d$ as long as $p^d>=n$, see [1] for $f$ and [2] or Lemma 3 for $q$.

#theorem[Theorem 1.][Let $n>=1$, let $k$ be the smallest integer with $p^k>=n$, and let $S$ be a set of $n$ points of $bb(F)_p^d$ that is not contained in an affine subspace of dimension $k$. If $p=3$, then $S$ contains at most $f(n-1)$ lines. If $p=2$, then $S$ contains at most $q(n-1)$ quads.]

For $n-1>p^(k-1)$ the bound is attained. Take a best set of $n-1$ points in a space of dimension $k$ and add a point outside this space. The new point lies on no line or quad with the others, because the last coordinates of a line or a quad have sum zero. For $p=3$ the theorem sharpens Theorem 1 of [1], which says only that $S$ has fewer than $f(n)$ lines. For $p=2$ it is Conjecture 6 of [3]. The formula for $q(n)$ that is derived there from the conjecture has been proved without it in [2] and, with a formal proof in Lean, in [4]. The conjecture is also used in [3] to determine the best sets, and this can be done now.

#theorem[Corollary 2.][The sets of $n$ points of $bb(F)_2^d$ with the largest number of quads are exactly the images of ${0,1,...,n-1}$ under affine bijections of the space. Here a point is written as an integer in binary.]

Equivalently, these are the sets of $n$ points with the largest additive energy, the number of solutions of $x+y=z+w$.

#sec[2. SET]

We use the notation and some facts from [1]. For a set $S$ of points of $bb(F)_3^d$ let $T(S)$ be the number of ordered triples of points of $S$ with sum zero, where equal entries are allowed. It equals $|S|$ plus six times the number of lines in $S$. So $F(n)=n+6f(n)$ is the largest value of $T$ for $n$ points. Put $F(0)=0$. Let $h=3^(k-1)>=3$ and for $0<=u<=2h$
$ G(u)=max{F(b)+F(c)+6b c : b+c=u, 0<=b,c<=h}. $
The following is proved in [1], Lemmas 2, 3, 5 and 6.

(A) Let $S_1,S_2,S_3$ be the parts of $S$ in three parallel hyperplanes that cover the space, and let $a>=b>=c$ be the numbers of their points. Then $T(S)<=T(S_1)+T(S_2)+T(S_3)+6b c$.

(B) If a set $S$ of $n$ points in a space with $V>n$ points has at most $n-t$ points in every hyperplane, then $T(S)<=n^2-3/2 n(1-n\/V)t$.

(C) $F(h-m)<=h^2-3h m+3m^2$ for $0<=m<=h$.

(D) $F(h+u)>=h^2+G(u)$ for $0<=u<=2h$, with equality for $u<=h\/3$.

(E) $G(0)=0$, $G(1)=1$, $G(u)<=2u^2$, $G(u)>=3/2 u^2$ for $u>=2$, and $G(u)-G(u-1)<=9/2 u-2$ for $u>=1$.

(F) $F(x+1)-F(x)>=1+3x(x-h)\/(2h)$ for $h<=x<3h$.

#proof[_(of Theorem 1 for $p=3$)_ We use induction on $n$. For $n<=2$ every set lies in an affine subspace of dimension $k$, and three points that do not form a line contain $0=f(2)$ lines. So let $n>=4$. Then $n=h+u$ with $h=3^(k-1)>=3$ and $1<=u<=2h$. Suppose that $S$ contains more than $f(n-1)$ lines. Then
$ T(S)>=n+6(f(n-1)+1)=F(n-1)+7. quad quad (1) $
We replace the space by the affine span of $S$. It has dimension greater than $k$, hence at least $9h$ points, and no hyperplane contains $S$. Let $a=n-t$ be the largest number of points of $S$ in a hyperplane, $E$ a hyperplane with $a$ points of $S$, and $b>=c$ the numbers of points in the two hyperplanes parallel to $E$. So $t>=1$, $b+c=t$ and $a>=b$.

If $a<=h$, then $S inter E$ spans $E$. Otherwise the span of $S inter E$ and one more point of $S$ lie in a common hyperplane, which would contain more than $a$ points. So $S inter E$ has dimension at least $k$, while $a<=3^(k-1)$. By the induction hypothesis it contains at most $f(a-1)$ lines. We get
$ T(S inter E)<=F(a-1)+1 "if" a<=h, quad quad T(S inter E)<=F(a) "if" a>h. quad quad (2) $

_The sizes $4<=n<=27$._ Here $h=3$ or $h=9$. For every $t$ we have the bound (B) with $V=9h$, which is the weakest case, and the bound from (A) and (2) with the best choice of $b$ and $c$. With the known values of $f(n)$ for $n<=27$ one finds that the smaller of the two is at most $F(n-1)+1$ for every $n$ and every $t$. This contradicts (1). The program `check/constants.py` goes through the 24 sizes.

_The sizes $n>27$._ Now $h>=27$. Put $r=u\/h$. From (1), (D) and $G(u-1)>=3/2 (u-1)^2-1/2$ we get $T(S)>=h^2+3/2 (u-1)^2+13/2$, and (B) gives $3/2 n(1-n\/(9h))t<=2h u-1/2 u^2+3u-8$. Since $n=h(1+r)$ and $6u<=2/9 h u$, this implies
$ t/h<(3(38/9 r-r^2))/((1+r)(8-r)). quad quad (3) $
The right-hand side is less than $0.76$ for $0<r<=2$, because $3(38/9 r-r^2)<0.76(8+7r-r^2)$.

_First case: $a<=h$._ Put $a=h-delta$ with $delta>=0$. Then $t=u+delta$. By (A), (2), (C) with $m=delta+1$, and (E)
$ T(S)&<=F(h-delta-1)+1+G(u+delta)\
&<=h^2+G(u-1)+1+(delta+1)(-3h+9/2 u+21/4 delta+1). $
From (3) we get $delta\/h<r(14/3-10r+r^2)\/((1+r)(8-r))$. So $r<1/2$, and since $(1+r)(8-r)>=8$ and $r^2<=r\/2$, we have $delta\/h<r(14/3-19/2 r)\/8<0.072$. The last bracket is less than $h(-3+9/4+0.378)+1<0$. Hence $T(S)<h^2+G(u-1)+1<=F(n-1)+1$, against (1).

_Second case: $a=h+s$ with $1<=s<=h\/3$._ Then $s+t=u$ and $b,c<=t<h$. By (A), (2) and (D) we have $T(S)<=h^2+G(s)+G(t)$. We show that $G(s)+G(t)<=G(u-1)+1$. Let $v$ be the larger and $w$ the smaller of the numbers $s$ and $t$. For $w=1$ equality holds. Let $w>=2$, and let $b'>=c'$ with $b'+c'=v$ give the value $G(v)$. One of the numbers $v,w$ is at most $h\/3$ and the other is less than $0.76h$, so $c'+w-1<=v\/2+w-1<h$. If we replace $c'$ by $c'+w-1$, then $F(c')$ grows by at least $w-1$ and $6b'c'$ by at least $3v(w-1)>=3w(w-1)$. So $G(u-1)>=G(v)+(3w+1)(w-1)=G(v)+2w^2-1+w(w-2)>=G(v)+G(w)-1$. Hence $T(S)<=h^2+G(u-1)+1<=F(n-1)+1$, against (1).

_Third case: $a>=4/3 h+1$._ By (A) and (2) we have $T(S)<=F(a)+b^2+c^2+6b c<=F(a)+2t^2$. If $t=1$, then $b=1$, $c=0$ and $T(S)<=F(a)+1=F(n-1)+1$, against (1). Let $t>=2$. At $x=4/3 h+1$ the right-hand side of (F) is greater than $2/3 h+7/2$, and for larger $x$ its slope is at least $5/2$. Adding (F) for $x=a,a+1,...,n-2$ we get
$ F(n-1)-F(a)>=(t-1)(2/3 h+1+5/4 t), $
and therefore $F(n-1)-F(a)-2t^2+1>=2/3 h(t-1)-3/4 t^2-1/4 t$. The right-hand side is a concave function of $t$. It is positive for $t=2$ and for $t=0.76h$, because $h>=27$, and hence for all $t$ in question. So $T(S)<=F(n-1)+1$, the final contradiction.]

#sec[3. EvenQuads]

Write the elements of $bb(F)_2^d$ as the integers $0,1,...,2^d-1$ in binary, so that addition is addition without carry. Let $I_n={0,1,...,n-1}$. For a set $A$ of $n$ points let $E(A)$ be the number of ordered quadruples of points of $A$ with sum zero. If two entries of such a quadruple are equal, then so are the other two. Hence
$ E(A)=24 dot ("number of quads in" A)+3n^2-2n. quad quad (4) $

#theorem[Lemma 3.][Among all sets of $n$ points the set $I_n$ has the largest number of quads.]

This is a special case of a theorem of Huczynska, Rakhmonov and Yip [2], and it is also proved in [4]. Here is a short proof by the same method of compression.

#proof[Let $v eq.not 0$. The space is the union of the disjoint pairs ${y,y+v}$. If $A$ contains only the larger point of a pair, replace it by the smaller one, for all pairs at the same time. We claim that $E$ does not decrease. The pairs form a space of dimension $d-1$. Consider four pairs with sum zero in this space that all meet $A$. If one of them is contained in $A$, the number of quadruples of $A$ in these pairs is half the number of choices, before and after the change. If all four pairs contain exactly one point of $A$, there is at most one such quadruple before the change. After the change there is exactly one: the smaller points are those with the coordinate 0 at the highest position of $v$, and so their sum is zero and not $v$. As long as $A$ contains a point $x$ and not a point $y<x$, we can take $v=x+y$ and make the sum of the numbers in $A$ smaller. The process ends with $I_n$.]

Let $h>=2$ be a power of 2 and $0<=t<=h$. The set $I_(h+t)$ consists of a subspace with $h$ points and a copy of $I_t$ outside. A quad contains an even number of points of each part. Three points of the subspace determine the fourth, and a pair outside is completed by $h\/2$ pairs of the subspace. So
$ q(h+t)=1/4 binom(h,3)+h/2 binom(t,2)+q(t), quad quad E(I_(h+t))=h^3+6h t^2+E(I_t). quad quad (5) $
Together with $q(0)=q(1)=0$ this determines all numbers $q(n)$, for instance $q(8)=14$, $q(16)=140$, $q(32)=1240$ and $q(64)=10416$.

#proof[_(of Theorem 1 for $p=2$)_ For $n<=2$ there is nothing to prove. Let $n>=3$ and $n=h+t$ with $h=2^(k-1)>=2$ and $1<=t<=h$. We replace the space by the affine span of $S$, which has $V>=4h$ points. No hyperplane contains $S$.

_First case: every hyperplane contains at most $h$ points of $S$._ For a linear function $ell$ let $z_ell$ be the sum of $(-1)^(ell(x))$ over $x in S$. For $ell eq.not 0$ the two levels of $ell$ have at most $h$ points, so $|z_ell|<=2h-n$. Since $sum_ell z_ell^2=V n$, $sum_ell z_ell^4=V E(S)$ and $z_0=n$, we get
$ E(S)<=n^4/V+(2h-n)^2(n-n^2/V)<=n^4/(4h)+(2h-n)^2(n-n^2/(4h))=h^3+h t^2+2t^3. $
In the second step we used that the coefficient $n^2(n^2-(2h-n)^2)$ of $1\/V$ is not negative. If $S$ had at least $q(n-1)$ quads, then by (4) and (5)
$ E(S)>=E(I_(n-1))+6n-5>=h^3+6h(t-1)^2+6n-5. $
But $6h(t-1)^2+6(h+t)-5-h t^2-2t^3>=h(6(t-1)^2+6-3t^2)+6t-5=3h(t-2)^2+6t-5>0$, where we used $t<=h$. So $S$ has fewer than $q(n-1)$ quads.

_Second case: some hyperplane contains $a=h+s$ points of $S$ with $s>=1$._ The other $b=t-s$ points lie in the parallel hyperplane, and $b>=1$. A quad with points on both sides has two on each. The sum of two points on the small side is not zero, and at most $floor(a\/2)=h\/2+floor(s\/2)$ pairs of points on the large side have the same sum. So $S$ has at most $q(h+s)+q(b)+(h\/2+floor(s\/2))binom(b,2)$ quads. We subtract this number from $q(n-1)=q(h+s+b-1)$. By (5) the result is
$ h/2 (s-1)(b-1)-floor(s/2) binom(b,2)+(q(s+b-1)-q(s)-q(b)). $
Since $b<=h$ and $floor(s\/2)<=s-1$, the first two terms have a sum that is not negative. The last bracket is not negative either: take best sets with $s$ and $b$ points in two subspaces that have only the point 0 in common, both containing 0. Their union has $s+b-1$ points and contains the quads of both. So $S$ has at most $q(n-1)$ quads.]

#proof[_(of Corollary 2)_ Affine bijections preserve the number of quads, so by Lemma 3 all these images are best sets. Conversely, let $S$ be a set of $n$ points with $q(n)$ quads. We use induction on $n$. For $n<=3$ any two sets of $n$ points are equivalent under affine bijections. Let $n=h+t>=4$ with a power $h>=2$ of 2 and $1<=t<=h$. Then $S$ lies in an affine subspace $U$ with $2h$ points. For $t>=2$ this follows from Theorem 1, because $q(n-1)<q(n)$ by (5). For $t=1$ only the first case of the last proof is possible, and there $S$ has fewer than $q(n-1)$ quads. We choose a point of $U$ as the origin. Let $C$ be the complement of $S$ in $U$. It has $h-t<n$ points. For a linear function on $U$ that is not zero, the sums $z_ell$ for $S$ and for $C$ add up to zero. So $E(S)-E(C)$ depends only on $h$ and $t$, and $C$ is a best set of $h-t$ points. By the induction hypothesis, applied to the space $U$, there is an affine bijection from ${0,...,2h-1}$ to $U$ that maps ${0,...,h-t-1}$ to $C$. It maps ${h-t,...,2h-1}$ to $S$, and this set is the image of ${0,...,n-1}$ under the map $x mapsto x+(2h-1)$. So $S$ is the image of ${0,...,n-1}$ under an affine bijection from ${0,...,2h-1}$ to $U$, and this map can be extended to an affine bijection of the whole space.]

#sec[4. Verification]

Theorem 1 and Corollary 2 have been verified in Lean 4.36.0 with Mathlib. The file `lean/Quads.lean` contains the case $p=2$: Theorem 1 is the theorem `conjecture6`, Corollary 2 is `best_unique`, and the formula for $q(h+t)$ in (5) is `recursion`. The file `lean/SharpLoss.lean` contains the case $p=3$ as `sharp_loss`, together with the facts from [1] that it needs. Only the standard axioms are used, and the independent kernel nanoda has checked both proofs. The attainment of the bounds, described after Theorem 1, is not part of the formal proof.

The program `check/spanning.cpp` goes through all $2^27$ subsets of $bb(F)_3^3$. Sets of 5, 6, 7, 8 and 9 points that do not lie in a plane contain at most 1, 2, 3, 5 and 8 lines, which are the numbers $f(n-1)$. The program `check/quads.py` goes through all subsets of $bb(F)_2^4$, confirms Lemma 3, Theorem 1 and Corollary 2 there, and compares formula (5) with the table in [3] for up to 63 cards. The program `check/constants.py` contains the finite part of the proof in Section 2. For $h=27,81,243,729$ it tests the bound for $t$ and the inequalities of the first and the third case, and for $h=27$ the inequality of the second case. All programs are run by `verify_packet.py`.

#sec[References]

#set text(size:9.8pt)
#set par(spacing:0.62em)

[1] BIOS × Delirium Research Lab, More properties never give more SETs: a proof of Kaplan's conjecture on lines in ternary space, research note, 1 January 2027, folder `kaplan-set-conjecture` of this repository.

[2] S. Huczynska, F. Rakhmonov, C. H. Yip, Majorization and additive tuples in $bb(Z)_2^n$, #link("https://arxiv.org/abs/2609.07855")[arXiv:2609.07855] (2026), Theorem 1.5.

[3] N. Byrapuram, H. Choi, A. Ge, S. Ge, T. Khovanova, S. Z. Lee, E. Liang, R. Mandal, A. Oki, D. Wu, M. Yang, Maximum number of quads, #link("https://arxiv.org/abs/2310.09695")[arXiv:2310.09695] (2023).

[4] Open Math Agents, proof in Lean of the formula for the maximum number of quads, #link("https://github.com/lefttosolve2/open-math-agents/pull/53200")[pull request 53200] (29 November 2026).

#v(3pt)
#text(size:9.2pt,fill:grey)[This is an AI-assisted research note. It has not been reviewed by an outside mathematician.]
